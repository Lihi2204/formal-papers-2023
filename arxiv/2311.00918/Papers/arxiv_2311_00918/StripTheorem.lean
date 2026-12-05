module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.EdgeSpectrum
public import Papers.arxiv_2311_00918.HaldaneChern
public import Papers.arxiv_2311_00918.StripEstimates

/-!
# Bulk-Edge Violation in Strips (`\label{thm:3}`) and Non-Vacuity Witnesses

This module proves Theorem 3 (`\label{thm:3}`) of `arXiv:2311.00918`, showing that for every
short-range parameter $\nu \in (0, 1]$, every strip width $L > 0$, and every vertical strip domain
$\Omega \subseteq [-L, L] \times \mathbb{Z}$ (as well as horizontal strips
$\Omega \subseteq \mathbb{Z} \times [-L, L]$), the Haldane construction yields bulk Hamiltonians
$H_\pm$ satisfying Assumption 1 on a spectral gap $\mathcal{G} \ni 0$ and an interface Hamiltonian
$H_e$ satisfying Assumption 2 with $0 \notin \Sigma(H_e)$. It also records the disproof showing
that the unscaled operator $H_e$ fails `Assumption2 1` for every $s \in \mathbb{R}$, together with
the half-plane conducting counterpart showing joint non-vacuity of Theorems 1 and 2 on the Haldane
models.

## Main declarations

- `theorem3`: full verbatim formalization of Theorem 3 (`\label{thm:3}`, `main2.tex:223`) for all
  $\nu \in (0, 1]$, $L > 0$, and $\Omega \subseteq [-L, L] \times \mathbb{Z}$.
- `theorem3_horizontal`: horizontal-strip variant for $\Omega \subseteq \mathbb{Z} \times [-L, L]$
  (`main2.tex:791`).
- `theorem3_unscaled_quarter`: unscaled Haldane construction $(H_+, H_-, H_e)$ for
  $\nu \in (0, 1/4]$.
- `not_assumption2_one_haldaneHe_forall_s`: disproof showing that the unscaled $H_e(s, \Omega)$
  violates `Assumption2 1` for every $s \in \mathbb{R}$ (`\label{prop: He_invertible}`).
- `theorem1_halfPlane_haldane_edge_spectrum`: half-plane non-vacuity witness showing that
  Theorem 1 closes the full Haldane gap when $\Omega = [0, \infty) \times \mathbb{Z}$.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- Section 1.3 (`\label{thm:3}`, `main2.tex:223-224`): `theorem3`, `theorem3_unscaled_quarter`.
- Section 5 (`\label{prop: He_invertible}`, `main2.tex:784-792`): `theorem3_horizontal`,
  `not_assumption2_one_haldaneHe_forall_s`.

## Formalization notes

- Proposition `\label{prop: He_invertible}` (`main2.tex:784`): the unscaled edge operator
  $H_e(s, \Omega)$ violates the $\nu$-short-range bound in Assumption 2 at $\nu = 1$ for every
  $s \in \mathbb{R}$ (`not_assumption2_one_haldaneHe_forall_s`), and its proof gives threshold
  $s \le \rho_0 (L + 1)^{-1}$ for $L > 0$ (matching $s \le \rho_0' L^{-1}$ for $L \ge 1$). Rescaling
  by `haldaneScale ν` yields `Assumption1`, `Assumption2`, and `theorem3` verbatim for all
  $\nu \in (0, 1]$ and $L > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open scoped ENNReal InnerProductSpace lp

/-! ### 1. Disproof of Unscaled `Assumption2 1` for All `s : ℝ` -/

private lemma one_le_norm_opBlock_haldane_e1Vec (s : ℝ) (σ : ℂ) :
    1 ≤ ‖opBlock haldaneH0 (0, 0) e1Vec + σ • opBlock (haldaneS s) (0, 0) e1Vec‖ := by
  have hH0 : opBlock haldaneH0 (0, 0) e1Vec = eBA := by
    rw [opBlock_haldaneH0, e1Vec_def, e2Vec_def]; simp
  have hS : opBlock (haldaneS s) (0, 0) e1Vec = ((s : ℂ) * Complex.I) • sigmaZ := by
    rw [opBlock_haldaneS, e1Vec_def, e2Vec_def]; simp
  rw [hH0, hS]
  let e0 : FiberSpace 2 := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0
  let v := (eBA + σ • (((s : ℂ) * Complex.I) • sigmaZ)) e0
  have hv1 : ‖v 1‖ = 1 := by
    simp [v, e0, EuclideanSpace.basisFun_apply]
  have h1v : 1 ≤ ‖v‖ := by
    calc (1 : ℝ) = ‖v 1‖ := hv1.symm
      _ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  simpa [he0_norm, v] using
    h1v.trans ((eBA + σ • (((s : ℂ) * Complex.I) • sigmaZ)).le_opNorm e0)

/-- Disproof showing that the unscaled Haldane edge Hamiltonian $H_e(s, \Omega)$ fails the
$\nu = 1$ short-range requirement of `Assumption2 1` for every next-nearest-neighbor parameter
$s \in \mathbb{R}$ and every domain $\Omega \subseteq \mathbb{Z}^2$. -/
theorem not_assumption2_one_haldaneHe_forall_s (s : ℝ) (Ω : Set (ℤ × ℤ)) :
    ¬ Assumption2 1 (haldaneHPos s) (haldaneHNeg s) (haldaneHe s Ω) Ω := by
  intro hA2
  have hsr := (isShortRange_iff.mp hA2.isShortRange_edge) (0, 0) e1Vec
  have hdist : l1Dist (0, 0) e1Vec = 1 := by
    rw [l1Dist_def, l1Norm_def, e1Vec_def]; norm_num
  have h1 : 1 ≤ ‖opBlock (haldaneHe s Ω) (0, 0) e1Vec‖ := by
    rw [opBlock_haldaneHe]
    exact one_le_norm_opBlock_haldane_e1Vec s _
  rw [hdist, inv_one, one_mul] at hsr
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 * 1 * 1 : ℝ) < 0), h1.trans hsr]

/-! ### 2. Main Strip Violation Theorem (`\label{thm:3}`) -/

private lemma notMem_spectrum_zero_smul {d : ℕ} {c : ℝ} (hc : 0 < c)
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (h : (0 : ℝ) ∉ spectrum ℝ H) :
    (0 : ℝ) ∉ spectrum ℝ ((c : ℂ) • H) := by
  have hreal : (c : ℂ) • H = c • H := Complex.coe_smul c H
  let u : ℝˣ := Units.mk0 c hc.ne'
  rw [hreal, show c • H = u • H from (Units.smul_def u H).symm,
    spectrum.unit_smul_eq_smul H u]
  intro ⟨x, hx, hux⟩
  have hx0 : x = 0 := by
    simpa [u, Units.smul_def, smul_eq_mul, hc.ne'] using hux
  exact h (hx0 ▸ hx)

/-- Theorem 3 (`\label{thm:3}`): for every short-range parameter $\nu \in (0, 1]$, every strip
half-width $L > 0$, and every vertical strip $\Omega \subseteq [-L, L] \times \mathbb{Z}$, there
exist bulk Hamiltonians $H_\pm$ satisfying Assumption 1 (`\label{a1}`) on an open spectral gap
$\mathcal{G}$ containing $0$ and an interface Hamiltonian $H_e$ satisfying Assumption 2
(`\label{a2}`) with $0 \notin \Sigma(H_e)$. -/
theorem theorem3 {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1) {L : ℝ} (hL : 0 < L)
    {Ω : Set (ℤ × ℤ)} (hΩ : ∀ x ∈ Ω, |(x.1 : ℝ)| ≤ L) :
    ∃ (H_pos H_neg H_e : LatticeL2 2 →L[ℂ] LatticeL2 2) (G : Set ℝ),
      (0 : ℝ) ∈ G ∧ Assumption1 ν H_pos H_neg G ∧
        Assumption2 ν H_pos H_neg H_e Ω ∧ (0 : ℝ) ∉ spectrum ℝ H_e := by
  obtain ⟨lam₀, hlam₀, hA1⟩ := assumption1_haldane_scaled
  obtain ⟨ρ₀, hρ₀, hHe⟩ := prop_He_invertible_scaled
  let s : ℝ := min 1 (ρ₀ * (L + 1)⁻¹)
  have hs0 : 0 < s := lt_min one_pos (mul_pos hρ₀ (inv_pos.2 (by linarith)))
  have hs : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs0, min_le_left _ _⟩
  have hsle : s ≤ ρ₀ * (L + 1)⁻¹ := min_le_right _ _
  obtain ⟨hA2, hspec⟩ := hHe ν hν L hL Ω hΩ s hs
  have hpos : 0 < haldaneScale ν * lam₀ * s :=
    mul_pos (mul_pos (haldaneScale_pos hν.1) hlam₀) hs0
  refine ⟨(haldaneScale ν : ℂ) • haldaneHPos s, (haldaneScale ν : ℂ) • haldaneHNeg s,
    (haldaneScale ν : ℂ) • haldaneHe s Ω,
    Set.Ioo (-(haldaneScale ν * lam₀ * s)) (haldaneScale ν * lam₀ * s),
    ⟨neg_lt_zero.2 hpos, hpos⟩, hA1 ν hν s hs, hA2, hspec hsle⟩

/-- Horizontal-strip counterpart of Theorem 3 (`main2.tex:791`): for every $\nu \in (0, 1]$,
$L > 0$, and horizontal strip $\Omega \subseteq \mathbb{Z} \times [-L, L]$, the rescaled Haldane
operators satisfy Assumptions 1 and 2 on a gap $\mathcal{G} \ni 0$ with $0 \notin \Sigma(H_e)$. -/
theorem theorem3_horizontal {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1) {L : ℝ} (hL : 0 < L)
    {Ω : Set (ℤ × ℤ)} (hΩ : ∀ x ∈ Ω, |(x.2 : ℝ)| ≤ L) :
    ∃ (H_pos H_neg H_e : LatticeL2 2 →L[ℂ] LatticeL2 2) (G : Set ℝ),
      (0 : ℝ) ∈ G ∧ Assumption1 ν H_pos H_neg G ∧
        Assumption2 ν H_pos H_neg H_e Ω ∧ (0 : ℝ) ∉ spectrum ℝ H_e := by
  obtain ⟨lam₀, hlam₀, hA1⟩ := assumption1_haldane_scaled
  obtain ⟨ρ₀, hρ₀, hspec⟩ := exists_pos_notMem_spectrum_zero_haldaneHe_strip_y
  let s : ℝ := min 1 (ρ₀ * (L + 1)⁻¹)
  have hs0 : 0 < s := lt_min one_pos (mul_pos hρ₀ (inv_pos.2 (by linarith)))
  have hs : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs0, min_le_left _ _⟩
  have hsle : s ≤ ρ₀ * (L + 1)⁻¹ := min_le_right _ _
  have hpos : 0 < haldaneScale ν * lam₀ * s :=
    mul_pos (mul_pos (haldaneScale_pos hν.1) hlam₀) hs0
  exact ⟨(haldaneScale ν : ℂ) • haldaneHPos s, (haldaneScale ν : ℂ) • haldaneHNeg s,
    (haldaneScale ν : ℂ) • haldaneHe s Ω,
    Set.Ioo (-(haldaneScale ν * lam₀ * s)) (haldaneScale ν * lam₀ * s),
    ⟨neg_lt_zero.2 hpos, hpos⟩, hA1 ν hν s hs,
    assumption2_smul_haldaneHe hν hs Ω,
    notMem_spectrum_zero_smul (haldaneScale_pos hν.1) (hspec L hL Ω hΩ s hs hsle)⟩

/-- Unscaled strip counterexample to bulk-edge correspondence for $\nu \in (0, 1/4]$ using the
unrescaled Haldane triple $(H_+(s), H_-(s), H_e(s, \Omega))$. -/
theorem theorem3_unscaled_quarter {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) (1 / 4)) {L : ℝ} (hL : 0 < L)
    {Ω : Set (ℤ × ℤ)} (hΩ : ∀ x ∈ Ω, |(x.1 : ℝ)| ≤ L) :
    ∃ (s : ℝ) (G : Set ℝ), s ∈ Set.Ioc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ G ∧
      Assumption1 ν (haldaneHPos s) (haldaneHNeg s) G ∧
        Assumption2 ν (haldaneHPos s) (haldaneHNeg s) (haldaneHe s Ω) Ω ∧
        (0 : ℝ) ∉ spectrum ℝ (haldaneHe s Ω) := by
  obtain ⟨lam₀, hlam₀, hA1⟩ := assumption1_haldane
  obtain ⟨ρ₀, hρ₀, hHe⟩ := prop_He_invertible_repaired
  let s : ℝ := min 1 (ρ₀ * (L + 1)⁻¹)
  have hs0 : 0 < s := lt_min one_pos (mul_pos hρ₀ (inv_pos.2 (by linarith)))
  have hs : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs0, min_le_left _ _⟩
  have hsle : s ≤ ρ₀ * (L + 1)⁻¹ := min_le_right _ _
  obtain ⟨hA2, hspec⟩ := hHe ν hν L hL Ω hΩ s hs
  have hpos : 0 < lam₀ * s := mul_pos hlam₀ hs0
  exact ⟨s, Set.Ioo (-(lam₀ * s)) (lam₀ * s), hs, ⟨neg_lt_zero.2 hpos, hpos⟩,
    hA1 ν hν s hs, hA2, hspec hsle⟩

/-! ### 3. Joint Non-Vacuity Witness for Theorems 1 and 2 on a Half-Plane -/

/-- The right half-plane $\Omega = \{\mathbf{x} \in \mathbb{Z}^2 : x_1 \ge 0\}$ has infinite
filling radius $\mathrm{Fr}(\Omega) = \infty$. -/
theorem fillingRadius_halfPlane_eq_top :
    fillingRadius {x : ℤ × ℤ | (0 : ℤ) ≤ x.1} = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let k : ℕ := Nat.ceil (r : ℝ)
  have hsub : l1Ball ((k : ℤ), 0) (r : ℝ) ⊆ {x : ℤ × ℤ | (0 : ℤ) ≤ x.1} := by
    intro y hy
    have hdist : |(y.1 : ℝ) - (k : ℝ)| + |(y.2 : ℝ) - 0| ≤ (r : ℝ) := by
      simpa only [mem_l1Ball_iff, l1Dist_eq_abs_add_abs, Int.cast_natCast, Int.cast_zero] using hy
    have hk : (r : ℝ) ≤ (k : ℝ) := Nat.le_ceil (r : ℝ)
    have habs : |(y.1 : ℝ) - (k : ℝ)| ≤ (r : ℝ) := by linarith [abs_nonneg ((y.2 : ℝ) - 0)]
    have hy0 : (0 : ℝ) ≤ (y.1 : ℝ) := by linarith [(abs_le.1 habs).1]
    exact_mod_cast hy0
  have h := le_fillingRadius_of_subset r.2 hsub
  rwa [ENNReal.ofReal_eq_coe_nnreal r.2] at h

/-- The left open half-plane $\Omega^c = \{\mathbf{x} \in \mathbb{Z}^2 : x_1 < 0\}$ has infinite
filling radius $\mathrm{Fr}(\Omega^c) = \infty$. -/
theorem fillingRadius_halfPlane_compl_eq_top :
    fillingRadius ({x : ℤ × ℤ | (0 : ℤ) ≤ x.1}ᶜ) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let k : ℕ := Nat.ceil (r : ℝ)
  have hsub : l1Ball (-((k : ℤ) + 1), 0) (r : ℝ) ⊆ ({x : ℤ × ℤ | (0 : ℤ) ≤ x.1}ᶜ) := by
    intro y hy
    have hdist : |(y.1 : ℝ) - (-((k : ℝ) + 1))| + |(y.2 : ℝ) - 0| ≤ (r : ℝ) := by
      simpa only [mem_l1Ball_iff, l1Dist_eq_abs_add_abs, Int.cast_neg, Int.cast_add,
        Int.cast_natCast, Int.cast_one, Int.cast_zero] using hy
    have hk : (r : ℝ) ≤ (k : ℝ) := Nat.le_ceil (r : ℝ)
    have habs : |(y.1 : ℝ) - (-((k : ℝ) + 1))| ≤ (r : ℝ) := by
      linarith [abs_nonneg ((y.2 : ℝ) - 0)]
    have hylt : (y.1 : ℝ) < 0 := by linarith [(abs_le.1 habs).2]
    have hylt' : y.1 < 0 := by exact_mod_cast hylt
    exact not_le.2 hylt'
  have h := le_fillingRadius_of_subset r.2 hsub
  rwa [ENNReal.ofReal_eq_coe_nnreal r.2] at h

/-- Joint non-vacuity of Theorems 1 and 2 on the rescaled Haldane model along a straight
half-plane interface $\Omega = [0, \infty) \times \mathbb{Z}$: Assumptions 1 and 2 hold with
$\mathrm{Fr}(\Omega) = \mathrm{Fr}(\Omega^c) = \infty$, and Theorem 1 forces the entire bulk
spectral gap $\mathcal{G} = (-c_\nu \lambda_0 s, c_\nu \lambda_0 s) \ni 0$ into
$\Sigma(c_\nu H_e(s, \Omega))$. -/
theorem theorem1_halfPlane_haldane_edge_spectrum {ν s : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ lam₀ > (0 : ℝ),
      let G := Set.Ioo (-(haldaneScale ν * lam₀ * s)) (haldaneScale ν * lam₀ * s)
      let Ω : Set (ℤ × ℤ) := {x : ℤ × ℤ | (0 : ℤ) ≤ x.1}
      (0 : ℝ) ∈ G ∧
        Assumption1 ν ((haldaneScale ν : ℂ) • haldaneHPos s)
          ((haldaneScale ν : ℂ) • haldaneHNeg s) G ∧
        Assumption2 ν ((haldaneScale ν : ℂ) • haldaneHPos s)
          ((haldaneScale ν : ℂ) • haldaneHNeg s)
          ((haldaneScale ν : ℂ) • haldaneHe s Ω) Ω ∧
        fillingRadius Ω = ⊤ ∧ fillingRadius Ωᶜ = ⊤ ∧
        G ⊆ spectrum ℝ ((haldaneScale ν : ℂ) • haldaneHe s Ω) := by
  obtain ⟨lam₀, hlam₀, hA1⟩ := assumption1_haldane_scaled
  let Ω : Set (ℤ × ℤ) := {x : ℤ × ℤ | (0 : ℤ) ≤ x.1}
  have hpos : 0 < haldaneScale ν * lam₀ * s :=
    mul_pos (mul_pos (haldaneScale_pos hν.1) hlam₀) hs.1
  have h1 := hA1 ν hν s hs
  have h2 := assumption2_smul_haldaneHe hν hs Ω
  have hΩ := fillingRadius_halfPlane_eq_top
  have hΩc := fillingRadius_halfPlane_compl_eq_top
  exact ⟨lam₀, hlam₀, ⟨neg_lt_zero.2 hpos, hpos⟩, h1, h2, hΩ, hΩc,
    theorem1 hν h1 h2 hΩ hΩc⟩

end Papers.arxiv_2311_00918
