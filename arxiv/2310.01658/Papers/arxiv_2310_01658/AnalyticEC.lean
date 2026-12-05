module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2310_01658.BoxBounds

import PaperLib.Analysis.Complex.MultivariableRouche
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Multivariable Analytic Systems Involving Euler's Gamma Function

Formalization of Proposition 4.2 (`\label{prop:analyticec}`, lines 1001–1032) and the introductory
example `Γ(z) = exp(1 / z)` (line 129) of Sebastian Eterović and Adele Padgett, *Some equations
involving the gamma function*, `arXiv:2310.01658` (`transAMS.tex`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».tendsto_cocompact_iff_forall_norm`: equivalence between cocompact
  limits on `Q_{α,0}^n` and uniform convergence as `max_i ‖z_i‖ → ∞`.
- `Papers.«arxiv-2310.01658».infinite_solutions_continuous_system`,
  `Papers.«arxiv-2310.01658».infinite_solutions_analytic_system`: Proposition 4.2 via product
  conformal boxes and multivariable Rouché's theorem.
- `Papers.«arxiv-2310.01658».infinite_solutions_Gamma_eq_exp_inv_gammaQuadrant`,
  `Papers.«arxiv-2310.01658».infinite_solutions_Gamma_eq_exp_inv`: infinitely many solutions to
  `Γ(z) = exp(1 / z)`.

## Source correspondence

- Introduction (`transAMS.tex`, line 129): `infinite_solutions_Gamma_eq_exp_inv`.
- Proposition 4.2 (`\label{prop:analyticec}`, lines 1001–1032):
  `infinite_solutions_analytic_system`.

-/

@[expose] public section

namespace Papers.arxiv_2310_01658

open Bornology Complex Filter Metric Set Topology
open scoped Real


/-! ### Limit at Infinity Characterization -/

/-- Convergence of `f : (Fin n → ℂ) → ℂ` along `cocompact (Fin n → ℂ) ⊓ 𝓟 S` to `w` is
equivalent to the explicit norm-threshold condition: for every `ε > 0`, there exists `M > 0` such
that `‖f z - w‖ < ε` for all `z ∈ S` with `M < ‖z‖`. -/
theorem tendsto_cocompact_iff_forall_norm {n : ℕ} {S : Set (Fin n → ℂ)}
    {f : (Fin n → ℂ) → ℂ} {w : ℂ} :
    Tendsto f (cocompact (Fin n → ℂ) ⊓ 𝓟 S) (𝓝 w) ↔
      ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ z ∈ S, M < ‖z‖ → ‖f z - w‖ < ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have hev := h ε hε
    rw [Filter.eventually_inf_principal, Filter.hasBasis_cocompact.eventually_iff] at hev
    obtain ⟨K, hK_comp, hK⟩ := hev
    obtain ⟨M, _, hKM⟩ := hK_comp.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Fin n → ℂ)
    refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z hzS hznorm ↦ ?_⟩
    have hzK : z ∉ K := fun hmem ↦ by
      have hle : ‖z‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hKM hmem
      linarith [le_max_left M 1]
    simpa [Complex.dist_eq] using hK hzK hzS
  · intro h ε hε
    obtain ⟨M, _, hM⟩ := h ε hε
    rw [Filter.eventually_inf_principal, Filter.hasBasis_cocompact.eventually_iff]
    refine ⟨Metric.closedBall (0 : Fin n → ℂ) M, isCompact_closedBall 0 M, fun z hzK hzS ↦ ?_⟩
    have hgt : M < ‖z‖ := by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hzK
      exact hzK
    simpa [Complex.dist_eq] using hM z hzS hgt

/-! ### Systems of Analytic Equations with Nonzero Limits at Infinity -/

/-- **Continuous multivariable Rouch\'e system for $\Gamma$**: for $n \ge 1$, let
$f_1, \dots, f_n : Q_{\alpha, 0}^n \to \mathbb{C}$ be continuous functions such that each $f_k$
converges to a nonzero complex limit $w_k \in \mathbb{C}^\times$ as $\|\mathbf{z}\| \to \infty$
within $Q_{\alpha, 0}^n$. Then the system $\Gamma(z_k) = f_k(z_1, \dots, z_n)$ ($k = 1, \dots, n$)
has infinitely many solutions in $Q_{\alpha, 0}^n$. -/
theorem infinite_solutions_continuous_system {n : ℕ} (hn : 0 < n)
    {f : Fin n → (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hw : ∀ k : Fin n, w k ≠ 0)
    (hf_cont : ∀ k : Fin n,
      ContinuousOn (f k) (Set.univ.pi fun _ : Fin n ↦ Complex.gammaQuadrant))
    (hf_lim : ∀ k : Fin n,
      Tendsto (f k)
        (cocompact (Fin n → ℂ) ⊓ 𝓟 (Set.univ.pi fun _ : Fin n ↦ Complex.gammaQuadrant))
        (𝓝 (w k))) :
    {z ∈ Set.univ.pi (fun _ : Fin n ↦ Complex.gammaQuadrant) |
      ∀ k : Fin n, Complex.Gamma (z k) = f k z}.Infinite := by
  let k0 : Fin n := ⟨0, hn⟩
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k0, Finset.mem_univ k0⟩
  let r : Fin n → ℝ := fun k ↦ ‖w k‖ / 2
  let R : Fin n → ℝ := fun k ↦ 2 * ‖w k‖
  let δ : ℝ := Finset.univ.inf' huniv_ne fun k ↦ ‖w k‖ / 2
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff huniv_ne).mpr fun k _ ↦ half_pos (norm_pos_iff.mpr (hw k))
  have hδ_le (k : Fin n) : δ ≤ ‖w k‖ / 2 := Finset.inf'_le _ (Finset.mem_univ k)
  have hlim_k : ∀ k : Fin n, ∃ M > (0 : ℝ),
      ∀ z ∈ Set.univ.pi (fun _ : Fin n ↦ Complex.gammaQuadrant),
        M < ‖z‖ → ‖f k z - w k‖ < δ := fun k ↦
    (tendsto_cocompact_iff_forall_norm.mp (hf_lim k)) δ hδ_pos
  choose M_k hM_k_pos hM_k using hlim_k
  let M : ℝ := Finset.univ.sup' huniv_ne M_k
  have hM_close : ∀ z ∈ Set.univ.pi (fun _ : Fin n ↦ Complex.gammaQuadrant),
      M < ‖z‖ → ∀ k : Fin n, ‖f k z - w k‖ < δ := fun z hz hznorm k ↦
    hM_k k z hz (lt_of_le_of_lt (Finset.le_sup' M_k (Finset.mem_univ k)) hznorm)
  suffices hbig : ∀ M₀ : ℝ, ∃ z ∈ Set.univ.pi (fun _ : Fin n ↦ Complex.gammaQuadrant),
      M₀ < ‖z‖ ∧ ∀ k : Fin n, Complex.Gamma (z k) = f k z by
    intro hfin
    let S : Finset (Fin n → ℂ) := hfin.toFinset
    by_cases hSne : S.Nonempty
    · let M₀ : ℝ := (S.image norm).sup' (hSne.image norm) id
      obtain ⟨z, hzQ, hz_gt, hz_sol⟩ := hbig M₀
      have hle : ‖z‖ ≤ M₀ :=
        Finset.le_sup' id (Finset.mem_image_of_mem norm (hfin.mem_toFinset.mpr ⟨hzQ, hz_sol⟩))
      linarith
    · obtain ⟨z, hzQ, _, hz_sol⟩ := hbig 0
      exact hSne ⟨z, hfin.mem_toFinset.mpr ⟨hzQ, hz_sol⟩⟩
  intro M₀
  let M₁ : ℝ := max (max M M₀) 1
  have hex_β : ∀ k : Fin n, ∃ β ∈ Complex.gammaQuadrant,
      M₁ < β.re ∧ ‖Complex.Gamma β‖ = r k ∧
      Complex.Gamma β = -(((r k / ‖w k‖ : ℝ) : ℂ) * w k) := fun k ↦
    exists_beta_opposite_ray (half_pos (norm_pos_iff.mpr (hw k))) (hw k) M₁
  choose β hβQ hβ_re hβ_norm hβ_dir using hex_β
  have hR_gt (k : Fin n) : ‖Complex.Gamma (β k)‖ < R k := by
    rw [hβ_norm k]; dsimp only [r, R]; linarith [norm_pos_iff.mpr (hw k)]
  let Ω_coord : Fin n → Set ℂ := fun k ↦ gammaBox (β k) (R k)
  let Ω : Set (Fin n → ℂ) := Set.univ.pi Ω_coord
  have hcl_sub (k : Fin n) : closure (Ω_coord k) ⊆ Complex.gammaQuadrant := fun z hz ↦ by
    rw [closure_gammaBox (hβQ k) (hR_gt k)] at hz
    exact hz.1
  have hcl_re (k : Fin n) {z : ℂ} (hz : z ∈ closure (Ω_coord k)) : M₁ < z.re :=
    (hβ_re k).trans_le (re_le_of_mem_closure_gammaBox (hβQ k) (hR_gt k) hz)
  have hcl_pi_sub : closure Ω ⊆ Set.univ.pi (fun _ : Fin n ↦ Complex.gammaQuadrant) := by
    rw [closure_pi_set]
    exact fun z hz k _ ↦ hcl_sub k (hz k trivial)
  have hcl_norm {z : Fin n → ℂ} (hz : z ∈ closure Ω) : M₁ < ‖z‖ := by
    rw [closure_pi_set] at hz
    have hre := hcl_re k0 (hz k0 trivial)
    have hre_pos : 0 < (z k0).re := by
      have : (1 : ℝ) ≤ M₁ := le_max_right _ _
      linarith
    have h1 : (z k0).re ≤ ‖z k0‖ := by
      simpa [abs_of_pos hre_pos] using Complex.abs_re_le_norm (z k0)
    have h2 : ‖z k0‖ ≤ ‖z‖ := norm_le_pi_norm z k0
    linarith
  let φ : Fin n → ℂ → ℂ := fun k z ↦ Complex.Gamma z - w k
  let g : (Fin n → ℂ) → (Fin n → ℂ) := fun z k ↦ Complex.Gamma (z k) - f k z
  have huniq_k : ∀ k : Fin n, ∃! z : ℂ, z ∈ Ω_coord k ∧ Complex.Gamma z = w k := fun k ↦ by
    have hw_pos : 0 < ‖w k‖ := norm_pos_iff.mpr (hw k)
    exact existsUnique_Gamma_eq_in_gammaBox_of_opposite_ray (r := r k) (R := R k) (hβQ k)
      (half_pos hw_pos) (by dsimp only [r]; linarith) (by dsimp only [R]; linarith) (hβ_dir k)
  choose x₀ hx₀_spec hx₀_uniq using huniq_k
  have hφ_cont (k : Fin n) : ContinuousOn (φ k) (closure (Ω_coord k)) := fun z hz ↦ by
    have hzQ := hcl_sub k hz
    exact ((Complex.hasDerivAt_Gamma_of_mem hzQ).continuousAt.sub
      continuousAt_const).continuousWithinAt
  have hg_cont : ContinuousOn g (closure Ω) := by
    refine continuousOn_pi.2 fun k ↦ ContinuousOn.sub ?_ ((hf_cont k).mono hcl_pi_sub)
    have hG_cont : ContinuousOn Complex.Gamma (closure (Ω_coord k)) := fun z hz ↦
      (Complex.hasDerivAt_Gamma_of_mem (hcl_sub k hz)).continuousAt.continuousWithinAt
    refine hG_cont.comp (continuous_apply k).continuousOn fun z hz ↦ ?_
    rw [closure_pi_set] at hz
    exact hz k trivial
  have hrouche : ∀ z ∈ frontier Ω, ∃ k : Fin n, ‖g z k - φ k (z k)‖ < ‖φ k (z k)‖ := by
    intro z hz
    rw [mem_frontier_univ_pi_iff (fun k ↦ isOpen_gammaBox (hβQ k) (hR_gt k))] at hz
    obtain ⟨hcl, k, hk_fr⟩ := hz
    refine ⟨k, ?_⟩
    rw [frontier_gammaBox_eq_gammaBoxBoundary (hβQ k) (hR_gt k)] at hk_fr
    have hz_cl : z ∈ closure Ω := by rw [closure_pi_set]; exact fun j _ ↦ hcl j
    have hznorm : M < ‖z‖ := by
      have hMle : M ≤ M₁ := (le_max_left M M₀).trans (le_max_left _ _)
      linarith [hcl_norm hz_cl]
    have hdiff : g z k - φ k (z k) = -(f k z - w k) := by dsimp only [g, φ]; ring
    rw [hdiff, norm_neg]
    have hclose : ‖f k z - w k‖ < δ := hM_close z (hcl_pi_sub hz_cl) hznorm k
    have hbdry := min_le_norm_Gamma_sub_on_gammaBoxBoundary (hβQ k)
      (half_pos (norm_pos_iff.mpr (hw k))) (hw k) (hβ_dir k) hk_fr
    have hmin_eq : min (‖w k‖ - r k) (R k - ‖w k‖) = ‖w k‖ / 2 := by
      dsimp only [r, R]
      have h1 : ‖w k‖ - ‖w k‖ / 2 = ‖w k‖ / 2 := by ring
      have h2 : 2 * ‖w k‖ - ‖w k‖ = ‖w k‖ := by ring
      rw [h1, h2, min_eq_left (by linarith [norm_pos_iff.mpr (hw k)])]
    rw [hmin_eq] at hbdry
    exact hclose.trans_le ((hδ_le k).trans hbdry)
  obtain ⟨z, hzΩ, hgz⟩ := Complex.exists_eq_zero_of_multivariableRouche_product
    (fun k ↦ isOpen_gammaBox (hβQ k) (hR_gt k))
    (fun k ↦ isBounded_gammaBox (hβQ k) (hR_gt k))
    (φ := φ) (φ' := fun k ↦ Complex.Gamma (x₀ k) * Complex.digamma (x₀ k)) (x₀ := x₀)
    hφ_cont (fun k ↦ (hx₀_spec k).1)
    (fun k ↦ sub_eq_zero.mpr (hx₀_spec k).2)
    (fun k z hz hφz ↦ hx₀_uniq k z ⟨hz, sub_eq_zero.mp hφz⟩)
    (fun k ↦ (Complex.hasDerivAt_Gamma_of_mem
      (hcl_sub k (subset_closure (hx₀_spec k).1))).sub_const (w k))
    (fun k ↦ mul_ne_zero
      (Complex.Gamma_ne_zero (Complex.nonpole_of_mem_gammaQuadrant
        (hcl_sub k (subset_closure (hx₀_spec k).1))))
      (Complex.digamma_ne_zero_of_re_pos_of_im_pos
        (Real.gammaMinPos_pos.trans
          (Complex.mem_gammaQuadrant_iff.mp (hcl_sub k (subset_closure (hx₀_spec k).1))).1)
        (Complex.mem_gammaQuadrant_iff.mp (hcl_sub k (subset_closure (hx₀_spec k).1))).2))
    hg_cont hrouche
  refine ⟨z, hcl_pi_sub (subset_closure hzΩ), ?_, fun k ↦ sub_eq_zero.mp (congrFun hgz k)⟩
  have hM₀le : M₀ ≤ M₁ := (le_max_right M M₀).trans (le_max_left _ _)
  linarith [hcl_norm (subset_closure hzΩ)]

/-- **Holomorphic systems with nonzero limits at infinity**: for $n \ge 1$, let
$f_1, \dots, f_n : Q_{\alpha, 0}^n \to \mathbb{C}$ be holomorphic functions such that each
$f_k(\mathbf{z})$ tends to a nonzero limit $w_k \in \mathbb{C}^\times$ as
$\|\mathbf{z}\| \to \infty$ within $Q_{\alpha, 0}^n$. Then the system
$\Gamma(z_k) = f_k(z_1, \dots, z_n)$ ($k = 1, \dots, n$) has infinitely many solutions in
$Q_{\alpha, 0}^n$. -/
theorem infinite_solutions_analytic_system {n : ℕ} (hn : 0 < n)
    {f : Fin n → (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hw : ∀ k : Fin n, w k ≠ 0)
    (hf_an : ∀ k : Fin n,
      AnalyticOnNhd ℂ (f k) (Set.univ.pi fun _ : Fin n ↦ Complex.gammaQuadrant))
    (hf_lim : ∀ k : Fin n,
      Tendsto (f k)
        (cocompact (Fin n → ℂ) ⊓ 𝓟 (Set.univ.pi fun _ : Fin n ↦ Complex.gammaQuadrant))
        (𝓝 (w k))) :
    {z ∈ Set.univ.pi (fun _ : Fin n ↦ Complex.gammaQuadrant) |
      ∀ k : Fin n, Complex.Gamma (z k) = f k z}.Infinite :=
  infinite_solutions_continuous_system hn hw (fun k ↦ (hf_an k).continuousOn) hf_lim

/-! ### Introductory Example: $\Gamma(z) = \exp(1 / z)$ -/

/-- The equation $\Gamma(z) = \exp(z^{-1})$ has infinitely many solutions in
`Complex.gammaQuadrant`. -/
theorem infinite_solutions_Gamma_eq_exp_inv_gammaQuadrant :
    {z ∈ Complex.gammaQuadrant | Complex.Gamma z = Complex.exp z⁻¹}.Infinite := by
  let f : Fin 1 → (Fin 1 → ℂ) → ℂ := fun _ z ↦ Complex.exp (z 0)⁻¹
  let w : Fin 1 → ℂ := fun _ ↦ 1
  have hf_an : ∀ k : Fin 1,
      AnalyticOnNhd ℂ (f k) (Set.univ.pi fun _ : Fin 1 ↦ Complex.gammaQuadrant) := by
    intro k z hz
    have hz0 : z 0 ≠ 0 := by
      have hre : 0 < (z 0).re :=
        Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp (hz 0 trivial)).1
      intro h0
      simp [h0] at hre
    have hproj : AnalyticAt ℂ (fun v : Fin 1 → ℂ ↦ v 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt z
    exact (hproj.inv hz0).cexp
  have hf_lim : ∀ k : Fin 1,
      Tendsto (f k)
        (cocompact (Fin 1 → ℂ) ⊓ 𝓟 (Set.univ.pi fun _ : Fin 1 ↦ Complex.gammaQuadrant))
        (𝓝 (w k)) := by
    intro k
    rw [tendsto_cocompact_iff_forall_norm]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (Complex.continuous_exp.continuousAt (x := (0 : ℂ))) ε hε
    refine ⟨δ⁻¹, inv_pos.mpr hδ_pos, fun z _ hznorm ↦ ?_⟩
    have hnorm0 : ‖z 0‖ = ‖z‖ := by
      refine le_antisymm (norm_le_pi_norm z 0) ?_
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg (z 0))]
      intro j
      fin_cases j
      exact le_rfl
    have hpos : 0 < ‖z 0‖ := lt_trans (inv_pos.mpr hδ_pos) (hnorm0.symm ▸ hznorm)
    have hdist : dist (z 0)⁻¹ (0 : ℂ) < δ := by
      rw [dist_zero_right, norm_inv]
      exact (inv_lt_comm₀ hpos hδ_pos).mpr (hnorm0.symm ▸ hznorm)
    simpa [f, w, Complex.dist_eq, Complex.exp_zero] using hδ hdist
  have hinf := infinite_solutions_analytic_system (n := 1) one_pos (fun _ ↦ one_ne_zero)
    hf_an hf_lim
  refine hinf.image (f := fun v : Fin 1 → ℂ ↦ v 0) ?_ |>.mono ?_
  · intro u _ v _ huv
    ext i
    fin_cases i
    exact huv
  · rintro _ ⟨v, ⟨hvQ, hvsol⟩, rfl⟩
    exact ⟨hvQ 0 trivial, hvsol 0⟩

/-- The equation $\Gamma(z) = \exp(z^{-1})$ has infinitely many pole-avoiding solutions in
$\mathbb{C} \setminus (-\mathbb{N})$. -/
theorem infinite_solutions_Gamma_eq_exp_inv :
    {z : ℂ | (∀ m : ℕ, z ≠ -(m : ℂ)) ∧ Complex.Gamma z = Complex.exp z⁻¹}.Infinite := by
  refine infinite_solutions_Gamma_eq_exp_inv_gammaQuadrant.mono ?_
  rintro z ⟨hzQ, hzeq⟩
  exact ⟨Complex.nonpole_of_mem_gammaQuadrant hzQ, hzeq⟩


end Papers.arxiv_2310_01658
