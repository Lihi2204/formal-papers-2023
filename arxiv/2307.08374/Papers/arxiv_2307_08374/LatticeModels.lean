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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2307_08374.TopologicalProtection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Lattice Hamiltonians, Driven Dynamics, and Intended-Domain Witness

This module formalizes the nonlinear eigenvalue problem, the three nonlinear Haldane lattice
Hamiltonians studied in the paper (on-site Kerr, saturable inversion-symmetry-breaking mass, and
next-nearest-neighbor Kerr), the driven nonlinear Schrödinger rate equation with a Gaussian
excitation source, and a concrete $2$-site intended-domain witness of a $2$-dimensional
topological nonlinear mode creating a change in `localChernNumber` at its nonlinear eigenenergy
with strictly positive linear and nonlinear localizer gaps.

## Main declarations

* `Papers.arxiv_2307_08374.IsNonlinearEigenpair`: nonlinear eigenvalue relation
  $H_{\mathrm{NL}}(\boldsymbol{\psi}) \boldsymbol{\psi} = E \boldsymbol{\psi}$ with
  $\boldsymbol{\psi} \ne 0$.
* `Papers.arxiv_2307_08374.kerrHamiltonian`: on-site Kerr nonlinear Hamiltonian
  $[H_0]_{nl} + g |\psi_n|^2 \delta_{nl}$, with Hermiticity and $U(1)$ gauge invariance.
* `Papers.arxiv_2307_08374.saturableMassHamiltonian`: saturable inversion-symmetry-breaking
  mass Hamiltonian $[H_0]_{nl} + \frac{\epsilon_n m_0}{1 + \gamma |\psi_n|^2} \delta_{nl}$, with
  Hermiticity and $U(1)$ gauge invariance.
* `Papers.arxiv_2307_08374.nnnKerrHamiltonian`: next-nearest-neighbor Kerr Hamiltonian
  $[H_0]_{nl} + g (|\psi_n|^2 + |\psi_l|^2) e^{i\phi_{nl}} \mathbf{1}_{l \in \llangle n \rrangle}$,
  with Hermiticity under symmetric adjacency and antisymmetric Haldane phases.
* `Papers.arxiv_2307_08374.gaussianSource`,
  `Papers.arxiv_2307_08374.IsDrivenNonlinearRateSolution`,
  `Papers.arxiv_2307_08374.isDrivenNonlinearRateSolution_stationary`: Gaussian excitation pulse
  and driven nonlinear Schrödinger rate equation, together with harmonic time evolution of
  stationary nonlinear eigenmodes in the undriven limit.
* `Papers.arxiv_2307_08374.exists_kerr_topologicalNonlinearMode2D`: concrete $2$-site on-site
  Kerr nonlinear eigenmode inducing a genuine change in `localChernNumber` at its nonlinear
  eigenenergy with strictly positive linear and nonlinear localizer gaps.

## Source correspondence

* `manuscript_v0.tex`, `eq:nl_eq` (lines 272–275),
  `eq:H_nl_e0` (lines 540–544), `eq:rate_eq` and Eq. (17) (lines 672–685),
  Eqs. (18)–(19) (lines 726–740), `eq:kerr_t2` (lines 794–798), `arXiv:2307.08374v1`.

## Formalization Notes

* Clarifies the single-site coupling indicator $\delta_{n, n_S}$ in `eq:rate_eq` (line 674) and
  the entrywise next-nearest-neighbor coupling indicator $\mathbf{1}_{l \in \llangle n \rrangle}$
  in `eq:kerr_t2` (line 796); see `README.md#formalization-notes`.
-/

public section

open Matrix Complex

namespace Papers.arxiv_2307_08374

/-- A nonzero state vector `ψ : ι → ℂ` and energy `E : ℂ` form a nonlinear eigenpair of
`H_NL : (ι → ℂ) → Matrix ι ι ℂ` when `H_NL ψ *ᵥ ψ = E • ψ`. -/
def IsNonlinearEigenpair {ι : Type*} [Fintype ι] (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (ψ : ι → ℂ) (E : ℂ) : Prop :=
  ψ ≠ 0 ∧ H_NL ψ *ᵥ ψ = E • ψ

/-- Unfolding lemma for `IsNonlinearEigenpair`. -/
@[simp]
theorem isNonlinearEigenpair_iff {ι : Type*} [Fintype ι] (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (ψ : ι → ℂ) (E : ℂ) :
    IsNonlinearEigenpair H_NL ψ E ↔ ψ ≠ 0 ∧ H_NL ψ *ᵥ ψ = E • ψ := by
  rfl

/-- On-site Kerr nonlinear Hamiltonian
`[H_NL(ψ)]_{nl} = [H₀]_{nl} + g * ‖ψ n‖^2 * δ_{nl}`. -/
noncomputable def kerrHamiltonian {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ) (g : ℝ)
    (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  H₀ + diagonal fun n ↦ ((g * ‖ψ n‖ ^ 2 : ℝ) : ℂ)

/-- Unfolding lemma for `kerrHamiltonian`. -/
theorem kerrHamiltonian_def {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ) (g : ℝ)
    (ψ : ι → ℂ) :
    kerrHamiltonian H₀ g ψ = H₀ + diagonal fun n ↦ ((g * ‖ψ n‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Entry evaluation lemma for `kerrHamiltonian`. -/
@[simp]
theorem kerrHamiltonian_apply {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ) (g : ℝ)
    (ψ : ι → ℂ) (n l : ι) :
    kerrHamiltonian H₀ g ψ n l =
      H₀ n l + if n = l then ((g * ‖ψ n‖ ^ 2 : ℝ) : ℂ) else 0 := by
  simp [kerrHamiltonian, diagonal_apply]

/-- Hermiticity of the on-site Kerr nonlinear Hamiltonian whenever `H₀` is Hermitian. -/
theorem isHermitian_kerrHamiltonian {ι : Type*} [DecidableEq ι] {H₀ : Matrix ι ι ℂ}
    (hH₀ : H₀.IsHermitian) (g : ℝ) (ψ : ι → ℂ) :
    (kerrHamiltonian H₀ g ψ).IsHermitian := by
  unfold kerrHamiltonian
  refine hH₀.add ?_
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [conjTranspose_apply, Complex.conj_ofReal]
  · simp [conjTranspose_apply, hij, Ne.symm hij]

/-- Global `U(1)` phase invariance of `kerrHamiltonian` for `‖c‖ = 1`. -/
theorem kerrHamiltonian_smul_unit {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ) (g : ℝ)
    {c : ℂ} (hc : ‖c‖ = 1) (ψ : ι → ℂ) :
    kerrHamiltonian H₀ g (c • ψ) = kerrHamiltonian H₀ g ψ := by
  unfold kerrHamiltonian
  congr 2
  ext n
  simp [hc]

/-- Saturable inversion-symmetry-breaking mass Hamiltonian
`[H_NL(ψ)]_{nl} = [H₀]_{nl} + (sublatticeSign n * m₀ / (1 + γ * ‖ψ n‖^2)) * δ_{nl}`. -/
noncomputable def saturableMassHamiltonian {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ)
    (m₀ γ : ℝ) (sublatticeSign : ι → ℝ) (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  H₀ + diagonal fun n ↦ ((sublatticeSign n * m₀ / (1 + γ * ‖ψ n‖ ^ 2) : ℝ) : ℂ)

/-- Unfolding lemma for `saturableMassHamiltonian`. -/
theorem saturableMassHamiltonian_def {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ)
    (m₀ γ : ℝ) (sublatticeSign : ι → ℝ) (ψ : ι → ℂ) :
    saturableMassHamiltonian H₀ m₀ γ sublatticeSign ψ =
      H₀ + diagonal fun n ↦ ((sublatticeSign n * m₀ / (1 + γ * ‖ψ n‖ ^ 2) : ℝ) : ℂ) := by
  rfl

/-- Hermiticity of `saturableMassHamiltonian` whenever `H₀` is Hermitian. -/
theorem isHermitian_saturableMassHamiltonian {ι : Type*} [DecidableEq ι] {H₀ : Matrix ι ι ℂ}
    (hH₀ : H₀.IsHermitian) (m₀ γ : ℝ) (sublatticeSign : ι → ℝ) (ψ : ι → ℂ) :
    (saturableMassHamiltonian H₀ m₀ γ sublatticeSign ψ).IsHermitian := by
  unfold saturableMassHamiltonian
  refine hH₀.add ?_
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [conjTranspose_apply, Complex.conj_ofReal]
  · simp [conjTranspose_apply, hij, Ne.symm hij]

/-- Global `U(1)` phase invariance of `saturableMassHamiltonian` for `‖c‖ = 1`. -/
theorem saturableMassHamiltonian_smul_unit {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ)
    (m₀ γ : ℝ) (sublatticeSign : ι → ℝ) {c : ℂ} (hc : ‖c‖ = 1) (ψ : ι → ℂ) :
    saturableMassHamiltonian H₀ m₀ γ sublatticeSign (c • ψ) =
      saturableMassHamiltonian H₀ m₀ γ sublatticeSign ψ := by
  unfold saturableMassHamiltonian
  congr 2
  ext n
  simp [hc]

/-- Next-nearest-neighbor Kerr nonlinear Hamiltonian
`[H_NL(ψ)]_{nl} = [H₀]_{nl} + g * (‖ψ n‖^2 + ‖ψ l‖^2) * exp (i * φ n l)` when `l ∈ nnn n`
(and `[H₀]_{nl}` otherwise), modeling Kerr-like next-nearest-neighbor couplings (`eq:kerr_t2`). -/
noncomputable def nnnKerrHamiltonian {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ) (g : ℝ)
    (nnn : ι → Finset ι) (φ : ι → ι → ℝ) (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  H₀ + Matrix.of fun n l ↦
    if l ∈ nnn n then
      (g : ℂ) * ((‖ψ n‖ ^ 2 + ‖ψ l‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((φ n l : ℂ) * Complex.I)
    else 0

/-- Entry evaluation lemma for `nnnKerrHamiltonian`. -/
@[simp]
theorem nnnKerrHamiltonian_apply {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ) (g : ℝ)
    (nnn : ι → Finset ι) (φ : ι → ι → ℝ) (ψ : ι → ℂ) (n l : ι) :
    nnnKerrHamiltonian H₀ g nnn φ ψ n l =
      H₀ n l +
        if l ∈ nnn n then
          (g : ℂ) * ((‖ψ n‖ ^ 2 + ‖ψ l‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((φ n l : ℂ) * Complex.I)
        else 0 := by
  simp [nnnKerrHamiltonian]

/-- Hermiticity of `nnnKerrHamiltonian` when `H₀` is Hermitian, the next-nearest-neighbor
relation `l ∈ nnn n` is symmetric, and the Haldane phase is antisymmetric (`φ l n = -φ n l`). -/
theorem isHermitian_nnnKerrHamiltonian {ι : Type*} [DecidableEq ι] {H₀ : Matrix ι ι ℂ}
    (hH₀ : H₀.IsHermitian) (g : ℝ) {nnn : ι → Finset ι} {φ : ι → ι → ℝ}
    (hnnn : ∀ n l, l ∈ nnn n ↔ n ∈ nnn l) (hφ : ∀ n l, φ l n = -φ n l) (ψ : ι → ℂ) :
    (nnnKerrHamiltonian H₀ g nnn φ ψ).IsHermitian := by
  unfold nnnKerrHamiltonian
  refine hH₀.add ?_
  ext n l
  simp only [conjTranspose_apply, of_apply]
  by_cases hln : l ∈ nnn n
  · have hnl : n ∈ nnn l := (hnnn n l).mp hln
    simp only [hln, hnl, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hexp : (starRingEnd ℂ) (Complex.exp ((φ l n : ℂ) * Complex.I)) =
        Complex.exp ((φ n l : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      rw [hφ l n]
      simp [Complex.conj_ofReal]
    rw [hexp, add_comm (‖ψ l‖ ^ 2) (‖ψ n‖ ^ 2)]
  · have hnl : n ∉ nnn l := fun h ↦ hln ((hnnn n l).mpr h)
    simp [hln, hnl]

/-- Global `U(1)` phase invariance of `nnnKerrHamiltonian` for `‖c‖ = 1`. -/
theorem nnnKerrHamiltonian_smul_unit {ι : Type*} [DecidableEq ι] (H₀ : Matrix ι ι ℂ) (g : ℝ)
    (nnn : ι → Finset ι) (φ : ι → ι → ℝ) {c : ℂ} (hc : ‖c‖ = 1) (ψ : ι → ℂ) :
    nnnKerrHamiltonian H₀ g nnn φ (c • ψ) = nnnKerrHamiltonian H₀ g nnn φ ψ := by
  unfold nnnKerrHamiltonian
  congr 1
  ext n l
  simp [hc]

/-- Gaussian input pulse `s_in(t) = s₀ * exp(i * ω * t) * exp(-(t - t₀)^2 / (2 * τ^2))`. -/
noncomputable def gaussianSource (s₀ : ℂ) (ω t₀ τ t : ℝ) : ℂ :=
  s₀ * Complex.exp ((ω * t : ℝ) * Complex.I) *
    ((Real.exp (-(t - t₀) ^ 2 / (2 * τ ^ 2)) : ℝ) : ℂ)

/-- At the temporal center `t = t₀`, `gaussianSource` has norm `‖s₀‖`. -/
theorem norm_gaussianSource_at_center (s₀ : ℂ) (ω t₀ τ : ℝ) :
    ‖gaussianSource s₀ ω t₀ τ t₀‖ = ‖s₀‖ := by
  unfold gaussianSource
  have h1 : ‖Complex.exp ((ω : ℂ) * (t₀ : ℂ) * Complex.I)‖ = 1 := by
    simpa using Complex.norm_exp_ofReal_mul_I (ω * t₀)
  simp [h1]

/-- Driven nonlinear Schrödinger rate equation
`i * (d/dt) ψ_n(t) = (H_NL(ψ(t)) *ᵥ ψ(t))_n + η_S * s_in(t) * δ_{n, n_S}` (`eq:rate_eq`). -/
def IsDrivenNonlinearRateSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H_NL : (ι → ℂ) → Matrix ι ι ℂ) (η_S : ℂ) (s_in : ℝ → ℂ) (n_S : ι)
    (ψ : ℝ → ι → ℂ) : Prop :=
  ∀ t : ℝ, ∀ n : ι,
    ∃ dψ : ℂ, HasDerivAt (fun s ↦ ψ s n) dψ t ∧
      Complex.I * dψ =
        (H_NL (ψ t) *ᵥ ψ t) n + if n = n_S then η_S * s_in t else 0

/-- Any stationary nonlinear eigenmode `(ψ₀, E)` evolves harmonically as
`ψ(t) = exp(-i * E * t) • ψ₀` under the undriven (`η_S = 0`) nonlinear rate equation whenever
`H_NL` is `U(1)`-gauge invariant. -/
theorem isDrivenNonlinearRateSolution_stationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_NL : (ι → ℂ) → Matrix ι ι ℂ}
    (hinv : ∀ (c : ℂ), ‖c‖ = 1 → ∀ φ, H_NL (c • φ) = H_NL φ)
    {ψ₀ : ι → ℂ} {E : ℝ} (heig : H_NL ψ₀ *ᵥ ψ₀ = (E : ℂ) • ψ₀)
    (s_in : ℝ → ℂ) (n_S : ι) :
    IsDrivenNonlinearRateSolution H_NL 0 s_in n_S
      (fun t n ↦ Complex.exp (-(E : ℂ) * (t : ℂ) * Complex.I) * ψ₀ n) := by
  intro t n
  let phase : ℝ → ℂ := fun s ↦ Complex.exp (-(E : ℂ) * (s : ℂ) * Complex.I)
  have hd_arg : HasDerivAt (fun s : ℝ ↦ -(E : ℂ) * (s : ℂ) * Complex.I)
      (-(E : ℂ) * Complex.I) t := by
    have hd_s : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa [mul_assoc] using (hd_s.const_mul (-(E : ℂ))).mul_const Complex.I
  have hd_phase : HasDerivAt phase (phase t * (-(E : ℂ) * Complex.I)) t :=
    hd_arg.cexp
  refine ⟨phase t * (-(E : ℂ) * Complex.I) * ψ₀ n, hd_phase.mul_const (ψ₀ n), ?_⟩
  have hnorm : ‖phase t‖ = 1 := by
    have hrew : -(E : ℂ) * (t : ℂ) * Complex.I = ((-E * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simpa [phase, hrew] using Complex.norm_exp_ofReal_mul_I (-E * t)
  have hstate : (fun k ↦ phase t * ψ₀ k) = phase t • ψ₀ := rfl
  have hH : (H_NL (fun k ↦ phase t * ψ₀ k) *ᵥ fun k ↦ phase t * ψ₀ k) n =
      phase t * ((E : ℂ) * ψ₀ n) := by
    rw [hstate, hinv (phase t) hnorm ψ₀, mulVec_smul, heig]
    simp
  rw [hH]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [zero_mul, ite_self, add_zero]
  linear_combination -(phase t * (E : ℂ) * ψ₀ n) * hI2

private lemma minAbsEigenvalue_pos_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℂ} (hM : M.IsHermitian) (hdet : M.det ≠ 0) :
    0 < minAbsEigenvalue hM := by
  rw [minAbsEigenvalue_def, Finset.lt_inf'_iff]
  intro i _
  refine abs_pos.mpr fun hi ↦ hdet ?_
  rw [hM.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma signature_ne_zero_of_det_re_neg_card_four {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (hcard : Fintype.card n = 4)
    (hdet : M.det.re < 0) :
    hM.signature ≠ 0 := by
  let e : Fin 4 ≃ n := (Fintype.equivFinOfCardEq hcard).symm
  have hprod : ∏ j : Fin 4, hM.eigenvalues (e j) < 0 := by
    have hdet_eq : M.det = ((∏ i : n, hM.eigenvalues i : ℝ) : ℂ) := by
      rw [hM.det_eq_prod_eigenvalues]
      exact (Complex.ofReal_prod Finset.univ hM.eigenvalues).symm
    have h1 := congrArg Complex.re hdet_eq
    rw [Complex.ofReal_re] at h1
    rw [e.prod_comp]
    linarith
  have hsig : hM.signature =
      ∑ j : Fin 4,
        if 0 < hM.eigenvalues (e j) then (1 : ℤ)
        else if hM.eigenvalues (e j) < 0 then -1 else 0 := by
    rw [hM.signature_def, ← e.sum_comp]
  have hne0 : ∀ j : Fin 4, hM.eigenvalues (e j) ≠ 0 := fun j hj ↦ by
    have hp0 : ∏ k : Fin 4, hM.eigenvalues (e k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    linarith
  have hsign : ∀ x : ℝ, x ≠ 0 →
      (if 0 < x then (1 : ℤ) else if x < 0 then -1 else 0) = if 0 < x then 1 else -1 := by
    intro x hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hnot : ¬ 0 < x := not_lt.mpr hlt.le
      simp [hnot, hlt]
    · exact absurd rfl hx
    · simp [hgt]
  rw [hsig, Fin.sum_univ_four, hsign _ (hne0 0), hsign _ (hne0 1), hsign _ (hne0 2),
    hsign _ (hne0 3)]
  rw [Fin.prod_univ_four] at hprod
  set a := hM.eigenvalues (e 0)
  set b := hM.eigenvalues (e 1)
  set c := hM.eigenvalues (e 2)
  set d := hM.eigenvalues (e 3)
  have ha := hne0 0; have hb := hne0 1; have hc := hne0 2; have hd := hne0 3
  by_cases ha_pos : 0 < a <;> by_cases hb_pos : 0 < b <;>
    by_cases hc_pos : 0 < c <;> by_cases hd_pos : 0 < d <;>
    simp only [ha_pos, hb_pos, hc_pos, hd_pos, ↓reduceIte]
  · norm_num
  · norm_num
  · norm_num
  · exfalso
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    have hpos : 0 < a * b * c * d :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos ha_pos hb_pos) hc_neg) hd_neg
    linarith
  · norm_num
  · exfalso
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    have hpos : 0 < a * b * c * d :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos hb_neg) hc_pos)
        hd_neg
    linarith
  · exfalso
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hpos : 0 < a * b * c * d :=
      mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha_pos hb_neg) hc_neg) hd_pos
    linarith
  · norm_num
  · norm_num
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    have hpos : 0 < a * b * c * d :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha_neg hb_pos) hc_pos)
        hd_neg
    linarith
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hpos : 0 < a * b * c * d :=
      mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha_neg hb_pos) hc_neg) hd_pos
    linarith
  · norm_num
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hpos : 0 < a * b * c * d :=
      mul_pos (mul_pos (mul_pos_of_neg_of_neg ha_neg hb_neg) hc_pos) hd_pos
    linarith
  · norm_num
  · norm_num
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    have hpos : 0 < a * b * c * d :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha_neg hb_neg) hc_neg)
        hd_neg
    linarith

private lemma signature_eq_zero_of_det_re_pos_trace_zero_card_four {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℂ} (hM : M.IsHermitian) (hcard : Fintype.card n = 4)
    (hdet : 0 < M.det.re) (htr : M.trace = 0) :
    hM.signature = 0 := by
  let e : Fin 4 ≃ n := (Fintype.equivFinOfCardEq hcard).symm
  have hprod : 0 < ∏ j : Fin 4, hM.eigenvalues (e j) := by
    have hdet_eq : M.det = ((∏ i : n, hM.eigenvalues i : ℝ) : ℂ) := by
      rw [hM.det_eq_prod_eigenvalues]
      exact (Complex.ofReal_prod Finset.univ hM.eigenvalues).symm
    have h1 := congrArg Complex.re hdet_eq
    rw [Complex.ofReal_re] at h1
    rw [e.prod_comp]
    linarith
  have hsum : ∑ j : Fin 4, hM.eigenvalues (e j) = 0 := by
    have htr_eq : M.trace = ((∑ i : n, hM.eigenvalues i : ℝ) : ℂ) := by
      rw [hM.trace_eq_sum_eigenvalues]
      exact (Complex.ofReal_sum Finset.univ hM.eigenvalues).symm
    have h1 := congrArg Complex.re htr_eq
    rw [htr, Complex.zero_re, Complex.ofReal_re] at h1
    rw [e.sum_comp]
    exact h1.symm
  have hsig : hM.signature =
      ∑ j : Fin 4,
        if 0 < hM.eigenvalues (e j) then (1 : ℤ)
        else if hM.eigenvalues (e j) < 0 then -1 else 0 := by
    rw [hM.signature_def, ← e.sum_comp]
  have hne0 : ∀ j : Fin 4, hM.eigenvalues (e j) ≠ 0 := fun j hj ↦ by
    have hp0 : ∏ k : Fin 4, hM.eigenvalues (e k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    linarith
  have hsign : ∀ x : ℝ, x ≠ 0 →
      (if 0 < x then (1 : ℤ) else if x < 0 then -1 else 0) = if 0 < x then 1 else -1 := by
    intro x hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hnot : ¬ 0 < x := not_lt.mpr hlt.le
      simp [hnot, hlt]
    · exact absurd rfl hx
    · simp [hgt]
  rw [hsig, Fin.sum_univ_four, hsign _ (hne0 0), hsign _ (hne0 1), hsign _ (hne0 2),
    hsign _ (hne0 3)]
  rw [Fin.prod_univ_four] at hprod
  rw [Fin.sum_univ_four] at hsum
  set a := hM.eigenvalues (e 0)
  set b := hM.eigenvalues (e 1)
  set c := hM.eigenvalues (e 2)
  set d := hM.eigenvalues (e 3)
  have ha := hne0 0; have hb := hne0 1; have hc := hne0 2; have hd := hne0 3
  by_cases ha_pos : 0 < a <;> by_cases hb_pos : 0 < b <;>
    by_cases hc_pos : 0 < c <;> by_cases hd_pos : 0 < d <;>
    simp only [ha_pos, hb_pos, hc_pos, hd_pos, ↓reduceIte]
  · linarith
  · exfalso
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    have hneg : a * b * c * d < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos ha_pos hb_pos) hc_pos) hd_neg
    linarith
  · exfalso
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hneg : a * b * c * d < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos ha_pos hb_pos) hc_neg) hd_pos
    linarith
  · norm_num
  · exfalso
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hneg : a * b * c * d < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos hb_neg) hc_pos)
        hd_pos
    linarith
  · norm_num
  · norm_num
  · exfalso
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    have hneg : a * b * c * d < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha_pos hb_neg) hc_neg)
        hd_neg
    linarith
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hneg : a * b * c * d < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha_neg hb_pos) hc_pos)
        hd_pos
    linarith
  · norm_num
  · norm_num
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    have hneg : a * b * c * d < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha_neg hb_pos) hc_neg)
        hd_neg
    linarith
  · norm_num
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    have hneg : a * b * c * d < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg ha_neg hb_neg) hc_pos) hd_neg
    linarith
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hneg : a * b * c * d < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha_neg hb_neg) hc_neg)
        hd_pos
    linarith
  · exfalso
    have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb_pos) hb
    have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
    have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd
    linarith

/-- Concrete intended-domain non-vacuity witness: there exists a `2`-site Hermitian system with
Pauli position operators `X = σ_x`, `Y = σ_y`, Hermitian linear Hamiltonian `H₀ = diag(-3/2, 3/2)`,
Kerr coefficient `g = 3/2`, and nonlinear eigenmode `(ψ_NL, E_NL) = (![1, 0], 0)` satisfying
`IsTopologicalNonlinearMode2D`, changing `localChernNumber` at `(x, y) = (1/2, 0)` from a nonzero
integer in the unoccupied lattice to `0` in the occupied state with strictly positive localizer
gaps in both regimes. -/
theorem exists_kerr_topologicalNonlinearMode2D :
    ∃ (X Y H₀ : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
      (hH₀ : H₀.IsHermitian) (g : ℝ) (ψ_NL : Fin 2 → ℂ) (E_NL : ℝ),
      IsTopologicalNonlinearMode2D 1 hX hY (kerrHamiltonian H₀ g)
        (isHermitian_kerrHamiltonian hH₀ g 0) ψ_NL
        (isHermitian_kerrHamiltonian hH₀ g ψ_NL) E_NL ∧
      localChernNumber 1 hX hY (isHermitian_kerrHamiltonian hH₀ g 0) (1 / 2) 0 E_NL ≠ 0 ∧
      localChernNumber 1 hX hY (isHermitian_kerrHamiltonian hH₀ g ψ_NL) (1 / 2) 0 E_NL = 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![-3 / 2, (3 / 2 : ℂ)]
  let g : ℝ := 3 / 2
  let ψ_NL : Fin 2 → ℂ := ![1, 0]
  let E_NL : ℝ := 0
  have hX : X.IsHermitian := TauCeti.isHermitian_pauli _
  have hY : Y.IsHermitian := TauCeti.isHermitian_pauli _
  have hH₀ : H₀.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H₀]
  have hψ_ne : ψ_NL ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [ψ_NL] at h
  have hHψ_eq : kerrHamiltonian H₀ g ψ_NL = diagonal ![0, (3 / 2 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kerrHamiltonian, H₀, g, ψ_NL]; norm_num
  have hH0_eq : kerrHamiltonian H₀ g 0 = diagonal ![-3 / 2, (3 / 2 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kerrHamiltonian, H₀, g]
  have heig : kerrHamiltonian H₀ g ψ_NL *ᵥ ψ_NL = (E_NL : ℂ) • ψ_NL := by
    rw [hHψ_eq]
    ext i
    fin_cases i <;> simp [ψ_NL, E_NL, mulVec, dotProduct, Fin.sum_univ_two]
  set hHK0 := isHermitian_kerrHamiltonian hH₀ g 0
  set hHKψ := isHermitian_kerrHamiltonian hH₀ g ψ_NL
  let eqv4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
      invFun := fun u ↦ match u with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 1
        | Sum.inr 0 => 2
        | Sum.inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun u ↦ by rcases u with i | i <;> fin_cases i <;> rfl }
  have hcard4 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have hdet0 : (chernLocalizer2D 1 X Y (kerrHamiltonian H₀ g 0) (1 / 2) 0 E_NL).det =
      -11 / 4 := by
    let mat0 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -3 / 2
      | 0, 2 => -1 / 2
      | 1, 1 => 3 / 2
      | 1, 2 => 2
      | 1, 3 => -1 / 2
      | 2, 0 => -1 / 2
      | 2, 1 => 2
      | 2, 2 => 3 / 2
      | 3, 1 => -1 / 2
      | 3, 3 => -3 / 2
      | _, _ => 0
    have hmat0 : (chernLocalizer2D 1 X Y (kerrHamiltonian H₀ g 0) (1 / 2) 0 E_NL).submatrix
        eqv4 eqv4 = mat0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat0, eqv4, hH0_eq, E_NL, chernLocalizer2D_def, X, Y, TauCeti.pauli_apply] <;>
        norm_num
    rw [← det_submatrix_equiv_self eqv4, hmat0, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hc0 : (mat0.submatrix Fin.succ (Fin.succAbove 0)).det = 9 / 4 := by
      have hsub : mat0.submatrix Fin.succ (Fin.succAbove 0) =
          Matrix.of fun r c : Fin 3 ↦
            match r, c with
            | 0, 0 => 3 / 2
            | 0, 1 => 2
            | 0, 2 => -1 / 2
            | 1, 0 => 2
            | 1, 1 => 3 / 2
            | 2, 0 => -1 / 2
            | 2, 2 => -3 / 2
            | _, _ => 0 := by
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      rw [hsub, Matrix.det_fin_three]
      simp only [of_apply]
      norm_num
    have hc2 : (mat0.submatrix Fin.succ (Fin.succAbove 2)).det = -5 / 4 := by
      have hsub : mat0.submatrix Fin.succ (Fin.succAbove 2) =
          Matrix.of fun r c : Fin 3 ↦
            match r, c with
            | 0, 1 => 3 / 2
            | 0, 2 => -1 / 2
            | 1, 0 => -1 / 2
            | 1, 1 => 2
            | 2, 1 => -1 / 2
            | 2, 2 => -3 / 2
            | _, _ => 0 := by
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      rw [hsub, Matrix.det_fin_three]
      simp only [of_apply]
      norm_num
    have hr00 : mat0 0 0 = -3 / 2 := rfl
    have hr01 : mat0 0 1 = 0 := rfl
    have hr02 : mat0 0 2 = -1 / 2 := rfl
    have hr03 : mat0 0 3 = 0 := rfl
    rw [hr00, hr01, hr02, hr03, hc0, hc2]
    norm_num
  have hdetψ : (chernLocalizer2D 1 X Y (kerrHamiltonian H₀ g ψ_NL) (1 / 2) 0 E_NL).det =
      5 / 8 := by
    let matψ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 2 => -1 / 2
      | 1, 1 => 3 / 2
      | 1, 2 => 2
      | 1, 3 => -1 / 2
      | 2, 0 => -1 / 2
      | 2, 1 => 2
      | 3, 1 => -1 / 2
      | 3, 3 => -3 / 2
      | _, _ => 0
    have hmatψ : (chernLocalizer2D 1 X Y (kerrHamiltonian H₀ g ψ_NL) (1 / 2) 0 E_NL).submatrix
        eqv4 eqv4 = matψ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matψ, eqv4, hHψ_eq, E_NL, chernLocalizer2D_def, X, Y, TauCeti.pauli_apply] <;>
        norm_num
    rw [← det_submatrix_equiv_self eqv4, hmatψ, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hm2 : (matψ.submatrix Fin.succ (Fin.succAbove 2)).det = -5 / 4 := by
      have hsub : matψ.submatrix Fin.succ (Fin.succAbove 2) =
          Matrix.of fun r c : Fin 3 ↦
            match r, c with
            | 0, 1 => 3 / 2
            | 0, 2 => -1 / 2
            | 1, 0 => -1 / 2
            | 1, 1 => 2
            | 2, 1 => -1 / 2
            | 2, 2 => -3 / 2
            | _, _ => 0 := by
        ext r c; fin_cases r <;> fin_cases c <;> rfl
      rw [hsub, Matrix.det_fin_three]
      simp only [of_apply]
      norm_num
    have hm00 : matψ 0 0 = 0 := rfl
    have hm01 : matψ 0 1 = 0 := rfl
    have hm02 : matψ 0 2 = -1 / 2 := rfl
    have hm03 : matψ 0 3 = 0 := rfl
    rw [hm00, hm01, hm02, hm03, hm2]
    norm_num
  have htrψ : (chernLocalizer2D 1 X Y (kerrHamiltonian H₀ g ψ_NL) (1 / 2) 0 E_NL).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_two, hHψ_eq, E_NL,
      chernLocalizer2D_def]
  have hgap0 : 0 < chernLocalizerGap2D 1 hX hY hHK0 (1 / 2) 0 E_NL := by
    rw [chernLocalizerGap2D_def]
    refine minAbsEigenvalue_pos_of_det_ne_zero _ ?_
    rw [hdet0]; norm_num
  have hgapψ : 0 < chernLocalizerGap2D 1 hX hY hHKψ (1 / 2) 0 E_NL := by
    rw [chernLocalizerGap2D_def]
    refine minAbsEigenvalue_pos_of_det_ne_zero _ ?_
    rw [hdetψ]; norm_num
  have hC0 : localChernNumber 1 hX hY hHK0 (1 / 2) 0 E_NL ≠ 0 := by
    rw [localChernNumber_def]
    have hsig_ne : (isHermitian_chernLocalizer2D 1 hX hY hHK0 (1 / 2) 0 E_NL).signature ≠ 0 := by
      refine signature_ne_zero_of_det_re_neg_card_four _ hcard4 ?_
      rw [hdet0]; norm_num
    intro hmul
    rcases mul_eq_zero.mp hmul with hhalf | hcast
    · norm_num at hhalf
    · exact hsig_ne (Int.cast_eq_zero.mp hcast)
  have hCψ : localChernNumber 1 hX hY hHKψ (1 / 2) 0 E_NL = 0 := by
    rw [localChernNumber_def]
    have hsig0 : (isHermitian_chernLocalizer2D 1 hX hY hHKψ (1 / 2) 0 E_NL).signature = 0 := by
      refine signature_eq_zero_of_det_re_pos_trace_zero_card_four _ hcard4 ?_ htrψ
      rw [hdetψ]; norm_num
    rw [hsig0]; simp
  refine ⟨X, Y, H₀, hX, hY, hH₀, g, ψ_NL, E_NL, ?_, hC0, hCψ⟩
  refine ⟨hψ_ne, heig, 1 / 2, 0, hgapψ, hgap0, ?_⟩
  rw [hCψ]
  exact hC0.symm

end Papers.arxiv_2307_08374
