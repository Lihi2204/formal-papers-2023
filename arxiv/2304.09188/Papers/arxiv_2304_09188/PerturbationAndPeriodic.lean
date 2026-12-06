module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Stålhammar, Cristiane Morais Smith,
   "Fractal Nodal Band Structures", arXiv:2304.09188 (v1), https://arxiv.org/abs/2304.09188v1,
   DOI: https://doi.org/10.1103/PhysRevResearch.5.043043. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Pauli
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2304_09188.MultibrotLemniscate

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perturbation Stability, Symmetry Breaking, and Periodic Models

This module formalizes Appendices A.2 and B of Stålhammar and Morais Smith
(`arXiv:2304.09188v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **$\mathcal{PT}$-symmetry preservation & stability (Appendix A.2, Eq. (A17), Fig. 7)**:
  characterization of $\mathcal{PT}$-preserving Pauli perturbations (`M.map star = M`),
  real squared-energy formula for `ptPreservingPerturbation`, divergence
  $E_\Delta^2 \to +\infty$ and intermediate-value stability of authentic defective EP2s along
  every ray from the origin under sub-leading ($n \ge 1$), bounded ($n \ge 1$), or linear-growth
  ($n \ge 2$) perturbations, the affine family of Fig. 7(a), and the constant-shift transition
  $\delta \sigma^x$ of Fig. 7(b)–(d) (gapping out $(0,0)$ for $|\delta| > |r|$ while retaining
  Fermi-surface pockets and EP2s around roots of $F_n(c, 2) = -\delta$).
* **Symmetry breaking & complete gapping (Appendix A.2, Eqs. (A18)–(A19))**: adding
  $\epsilon \sigma^y$ with real $\epsilon \ne 0$ breaks $\mathcal{PT}$ symmetry and yields two
  distinct eigenvalues everywhere when $r \ne 0$, emptying the EP locus in $\mathbb{R}^2$.
* **Periodic lattice models (Appendix B, Eqs. (B1)–(B3), Fig. 8)**: the $2\pi$-periodic
  $\mathcal{PT}$-symmetric Hamiltonian `periodicPTFractalHam2D`, its squared energy, its exact
  defective EP2 characterization, and existence of a genuine defective EP2 along the diagonal
  $t \in (0, \pi/2)$ for all $d \ge 1$ and $n \ge 1$.

## Source correspondence

* `Main_Resub.tex` (`arXiv:2304.09188v1`):
  - Appendix A.2, Eq. (A17) & Fig. 7 ->
    `unperturbedMandelbrotHam`, `ptPreservingPerturbation`, `perturbedMandelbrotHam`,
    `affinePTPerturbation`, `constShiftMandelbrotHam`, `exists_affinePT_ep2_on_ray`,
    `exists_root_constShift_and_pocket`
  - Appendix A.2, lines 528–535 & Eq. (A19) ->
    `symmetryBreakingPerturbedHam`, `symmetryBreakingPerturbedHam_sq`,
    `symmetryBreakingPerturbedHam_ep_gapped`, `symmetryBreakingPerturbedHam_epLocus_eq_empty`
  - Appendix B, Eqs. (B1)–(B3) & Fig. 8 ->
    `periodicPTFractalHam2D`, `periodicPTFractalHam2D_periodic_kx`,
    `periodicPTFractalHam2D_periodic_ky`, `periodicPTFractalHam2D_ep2_iff`,
    `exists_periodicPTFractalEP2_diagonal`

## Formalization Notes

* In Fig. 7(a) and line 526, the text writes a "symmetry-preserving" perturbation as
  $10^{-1}(\alpha_i + \beta_i k_x + \gamma_i k_y)\sigma^i$ summed over $i = x, y, z$ with real
  $\alpha_i, \beta_i, \gamma_i \in [0, 1]$, omitting the imaginary factor $i$ on $\sigma^y$. As
  shown in `ptSymmPauliVec_iff` and `map_star_literalAffinePerturbation_iff`, a real nonzero
  $\sigma^y$ term breaks $U_{\mathcal{PT}} = I_2$ symmetry and gaps out EPs; the intended
  $\mathcal{PT}$-symmetric perturbation carries $i$ on $\sigma^y$ (`affinePTPerturbation`).
* In Fig. 8, the caption cites $r = 2$, although Eqs. (B1)–(B3) replace $r$ by
  $\cos k_x + \cos k_y$ (whose maximum modulus is $2$).
-/

public section

namespace Papers.arxiv_2304_09188

open Polynomial

/-! ### Auxiliary Polynomial and Growth Properties of Multibrot Iterates -/

private noncomputable def multibrotPoly (d : ℕ) : ℕ → ℂ[X]
  | 0 => 0
  | n + 1 => multibrotPoly d n ^ d + Polynomial.X

private theorem eval_multibrotPoly (d n : ℕ) (c : ℂ) :
    (multibrotPoly d n).eval c = multibrotIter d n c := by
  induction n with
  | zero => simp [multibrotPoly]
  | succ n ih => simp [multibrotPoly, ih]

private theorem continuous_multibrotIter (d n : ℕ) : Continuous (multibrotIter d n) := by
  induction n with
  | zero =>
    simpa [funext (multibrotIter_zero_step d)] using continuous_const
  | succ n ih =>
    have hfun : multibrotIter d (n + 1) = fun c ↦ multibrotIter d n c ^ d + c := by
      ext c; exact multibrotIter_succ_step d n c
    rw [hfun]
    exact (ih.pow d).add continuous_id

private theorem continuous_multibrotIter_line (d n : ℕ) (x₀ y₀ ux uy : ℝ) :
    Continuous fun t : ℝ ↦
      multibrotIter d n (((x₀ + t * ux : ℝ) : ℂ) + ((y₀ + t * uy : ℝ) : ℂ) * Complex.I) :=
  (continuous_multibrotIter d n).comp
    ((Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const))).add
      ((Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const))

private theorem monic_and_natDegree_multibrotPoly {d : ℕ} (hd : 2 ≤ d) :
    ∀ {n : ℕ}, 1 ≤ n → (multibrotPoly d n).Monic ∧ (multibrotPoly d n).natDegree = d ^ (n - 1)
  | 0, hn => by omega
  | 1, _ => by
    have hd0 : d ≠ 0 := by omega
    simp [multibrotPoly, zero_pow hd0]
  | n + 2, _ => by
    have ih := monic_and_natDegree_multibrotPoly hd (by omega : 1 ≤ n + 1)
    set p := multibrotPoly d (n + 1)
    have hmon_pow : (p ^ d).Monic := ih.1.pow d
    have hdeg_pow : (p ^ d).natDegree = d * p.natDegree := ih.1.natDegree_pow d
    have hdeg_pos : 1 ≤ p.natDegree := by rw [ih.2]; exact Nat.one_le_pow n d (by omega)
    have hdeg_gt : (Polynomial.X : ℂ[X]).natDegree < (p ^ d).natDegree := by
      rw [Polynomial.natDegree_X, hdeg_pow]; nlinarith
    have hdeg_add : (p ^ d + Polynomial.X).natDegree = (p ^ d).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_gt
    have hmon_add : (p ^ d + Polynomial.X).Monic := by
      rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
      · exact hmon_pow
      · exact Polynomial.degree_lt_degree hdeg_gt
    refine ⟨hmon_add, ?_⟩
    change (p ^ d + Polynomial.X).natDegree = d ^ (n + 1)
    rw [hdeg_add, hdeg_pow, ih.2]
    simp only [Nat.add_sub_cancel]
    ring

private theorem exists_multibrotIter_eq {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) (a : ℂ) :
    ∃ c : ℂ, multibrotIter d n c = a := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hone : ∀ m : ℕ, ∀ c : ℂ, multibrotIter 1 m c = (m : ℂ) * c := by
      intro m c
      induction m with
      | zero => simp
      | succ m ih => rw [multibrotIter_succ_step, pow_one, ih]; push_cast; ring
    refine ⟨a / (n : ℂ), ?_⟩
    rw [hone]
    exact mul_div_cancel₀ a (Nat.cast_ne_zero.mpr (by omega))
  · have hpoly := monic_and_natDegree_multibrotPoly hd2 hn
    let q := multibrotPoly d n - Polynomial.C a
    have hdeg_ca : (Polynomial.C a).natDegree < (multibrotPoly d n).natDegree := by
      rw [Polynomial.natDegree_C, hpoly.2]; exact Nat.one_le_pow (n - 1) d (by omega)
    have hq_deg : q.natDegree = (multibrotPoly d n).natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_ca
    have hq_pos : 0 < q.degree := by
      rw [Polynomial.natDegree_pos_iff_degree_pos.symm, hq_deg, hpoly.2]
      exact Nat.one_le_pow (n - 1) d (by omega)
    obtain ⟨c, hc⟩ := Complex.exists_root hq_pos
    refine ⟨c, ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, eval_multibrotPoly,
      sub_eq_zero] at hc
    exact hc

private theorem norm_multibrotIter_ge {d : ℕ} (hd : 2 ≤ d) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {c : ℂ}, 2 ≤ ‖c‖ → ‖c‖ ≤ ‖multibrotIter d n c‖
  | 0, hn, _, _ => by omega
  | 1, _, c, _ => by rw [multibrotIter_one_step (by omega : 1 ≤ d)]
  | n + 2, _, c, hc => by
    have ih := norm_multibrotIter_ge hd (by omega : 1 ≤ n + 1) hc
    set z := multibrotIter d (n + 1) c
    have hz2 : 2 ≤ ‖z‖ := le_trans hc ih
    have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ d := pow_le_pow_right₀ (by linarith) hd
    have htri : ‖z ^ d‖ ≤ ‖z ^ d + c‖ + ‖c‖ := by simpa using norm_sub_le (z ^ d + c) c
    rw [norm_pow] at htri
    rw [multibrotIter_succ_step]
    nlinarith

private theorem norm_multibrotIter_ge_half_sq {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 2 ≤ n)
    {c : ℂ} (hc : 2 ≤ ‖c‖) : ‖c‖ ^ 2 / 2 ≤ ‖multibrotIter d n c‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have ih := norm_multibrotIter_ge hd (by omega : 1 ≤ k + 1) hc
  set z := multibrotIter d (k + 1) c
  have hz2 : 2 ≤ ‖z‖ := le_trans hc ih
  have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ d := pow_le_pow_right₀ (by linarith) hd
  have htri : ‖z ^ d‖ ≤ ‖z ^ d + c‖ + ‖c‖ := by simpa using norm_sub_le (z ^ d + c) c
  rw [norm_pow] at htri
  rw [multibrotIter_succ_step]
  nlinarith

private lemma norm_ray_complex (t θ : ℝ) (ht : 0 ≤ t) :
    ‖((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I‖ = t := by
  have hsq :
      ‖((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I‖ ^ 2 = t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    calc
      t * Real.cos θ * (t * Real.cos θ) + t * Real.sin θ * (t * Real.sin θ)
          = t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)]

private theorem sq_add_ge_half_sq_sub_sq (a b : ℝ) : a ^ 2 / 2 - b ^ 2 ≤ (a + b) ^ 2 := by
  have h : 0 ≤ (a + 2 * b) ^ 2 / 2 := by positivity
  linarith

private theorem not_diagonalizable_of_sq_eq_zero_of_ne_zero {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsq : H * H = 0) (hne : H ≠ 0) :
    ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (D : Fin 2 → ℂ),
      H = P.val * Matrix.diagonal D * P.inv := by
  rintro ⟨P, D, rfl⟩
  have hdiag_sq : Matrix.diagonal D * Matrix.diagonal D = 0 := by
    have h1 := congr_arg (fun M ↦ P.inv * M * P.val) hsq
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    have hmul :
        P.inv * (P.val * Matrix.diagonal D * P.inv * (P.val * Matrix.diagonal D * P.inv)) * P.val =
          Matrix.diagonal D * Matrix.diagonal D := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P.inv P.val, P.inv_val, Matrix.one_mul,
        ← Matrix.mul_assoc P.inv P.val, P.inv_val, Matrix.one_mul, Matrix.mul_one]
    rwa [hmul] at h1
  rw [Matrix.diagonal_mul_diagonal] at hdiag_sq
  have hD0 : ∀ i : Fin 2, D i = 0 := fun i ↦ by
    have hii := congr_fun (congr_fun hdiag_sq i) i
    simpa [Matrix.diagonal_apply_eq] using hii
  have hD : Matrix.diagonal D = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hD0 i]
    · simp [Matrix.diagonal_apply_ne _ hij]
  apply hne
  simp [hD]

/-! ### $\mathcal{PT}$-Symmetry Preservation and Unperturbed Mandelbrot Model (Eq. A17) -/

/-- Under $U_{\mathcal{PT}} = I_2$, a traceless Pauli expansion
$\mathbf{d} \cdot \boldsymbol{\sigma}$ preserves entrywise reality (`M.map star = M`) if and only
if $d_0, d_2 \in \mathbb{R}$ and $d_1 \in i \mathbb{R}$. -/
theorem ptSymmPauliVec_iff (d : Fin 3 → ℂ) :
    (Matrix.pauliVec d).map star = Matrix.pauliVec d ↔
      (d 0).im = 0 ∧ (d 1).re = 0 ∧ (d 2).im = 0 := by
  rw [Matrix.map_star_pauliVec, ← sub_eq_zero]
  have hsub :
      Matrix.pauliVec ![star (d 0), -star (d 1), star (d 2)] - Matrix.pauliVec d =
        Matrix.pauliVec ![star (d 0) - d 0, -star (d 1) - d 1, star (d 2) - d 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsub, Matrix.pauliVec_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h0), ?_,
      Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h2)⟩
    have hre := congr_arg Complex.re (sub_eq_zero.mp h1)
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
    linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨sub_eq_zero.mpr (Complex.conj_eq_iff_im.mpr h0), sub_eq_zero.mpr ?_,
      sub_eq_zero.mpr (Complex.conj_eq_iff_im.mpr h2)⟩
    apply Complex.ext <;> simp [h1]

/-- Adding a traceless perturbation $\mathbf{p} \cdot \boldsymbol{\sigma}$ to any
$\mathcal{PT}$-symmetric matrix preserves `M.map star = M` if and only if
$(p_0).\mathrm{im} = 0$, $(p_1).\mathrm{re} = 0$, and $(p_2).\mathrm{im} = 0$. -/
theorem ptSymm_add_pauliVec_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.map star = A)
    (p : Fin 3 → ℂ) :
    (A + Matrix.pauliVec p).map star = A + Matrix.pauliVec p ↔
      (p 0).im = 0 ∧ (p 1).re = 0 ∧ (p 2).im = 0 := by
  have hmap : (A + Matrix.pauliVec p).map star = A.map star + (Matrix.pauliVec p).map star := by
    ext i j; simp
  rw [hmap, hA, add_right_inj, ptSymmPauliVec_iff]

/-- Unperturbed 2D $\mathcal{PT}$-symmetric Mandelbrot Hamiltonian (Appendix A.2, Eq. (A17)):
$\mathcal{H} = \mathrm{Re}[F_n(k_x + i k_y, 2)]\sigma^x +
\mathrm{Im}[F_n(k_x + i k_y, 2)]\sigma^z + i r \sigma^y$. -/
def unperturbedMandelbrotHam (n : ℕ) (r kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.pauliVec
    ![((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re : ℂ),
      Complex.I * (r : ℂ),
      ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im : ℂ)]

/-- Definitional unfolding of `unperturbedMandelbrotHam`. -/
theorem unperturbedMandelbrotHam_def (n : ℕ) (r kx ky : ℝ) :
    unperturbedMandelbrotHam n r kx ky =
      Matrix.pauliVec
        ![((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re : ℂ),
          Complex.I * (r : ℂ),
          ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im : ℂ)] := by
  rw [unperturbedMandelbrotHam.eq_1]

/-- Eq. (A17) written as a linear combination of $\sigma^x$, $\sigma^z$, and $i r \sigma^y$. -/
theorem unperturbedMandelbrotHam_eq_add (n : ℕ) (r kx ky : ℝ) :
    unperturbedMandelbrotHam n r kx ky =
      ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re : ℂ) • Matrix.pauliXFin ℂ +
        ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im : ℂ) • Matrix.pauliZFin ℂ +
        (Complex.I * (r : ℂ)) • Matrix.pauliYFin := by
  rw [unperturbedMandelbrotHam_def, Matrix.pauliVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  abel

/-- `unperturbedMandelbrotHam` is $\mathcal{PT}$-symmetric (`M.map star = M`). -/
theorem map_star_unperturbedMandelbrotHam (n : ℕ) (r kx ky : ℝ) :
    (unperturbedMandelbrotHam n r kx ky).map star = unperturbedMandelbrotHam n r kx ky := by
  rw [unperturbedMandelbrotHam_def, ptSymmPauliVec_iff]
  simp

/-- General $\mathcal{PT}$-symmetry-preserving two-band perturbation:
$\delta_x \sigma^x + i \delta_y \sigma^y + \delta_z \sigma^z$ for real functions
$\delta_x, \delta_y, \delta_z : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def ptPreservingPerturbation (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (δx kx ky : ℂ) • Matrix.pauliXFin ℂ +
    ((Complex.I * (δy kx ky : ℂ)) • Matrix.pauliYFin) +
    (δz kx ky : ℂ) • Matrix.pauliZFin ℂ

/-- Definitional unfolding of `ptPreservingPerturbation`. -/
theorem ptPreservingPerturbation_def (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    ptPreservingPerturbation δx δy δz kx ky =
      (δx kx ky : ℂ) • Matrix.pauliXFin ℂ +
        ((Complex.I * (δy kx ky : ℂ)) • Matrix.pauliYFin) +
        (δz kx ky : ℂ) • Matrix.pauliZFin ℂ := by
  rw [ptPreservingPerturbation.eq_1]

/-- Pauli-vector form of `ptPreservingPerturbation`. -/
theorem ptPreservingPerturbation_eq_pauliVec (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    ptPreservingPerturbation δx δy δz kx ky =
      Matrix.pauliVec ![(δx kx ky : ℂ), Complex.I * (δy kx ky : ℂ), (δz kx ky : ℂ)] := by
  rw [ptPreservingPerturbation_def, Matrix.pauliVec_def]
  simp

/-- Every `ptPreservingPerturbation` satisfies entrywise reality (`M.map star = M`). -/
theorem map_star_ptPreservingPerturbation (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    (ptPreservingPerturbation δx δy δz kx ky).map star =
      ptPreservingPerturbation δx δy δz kx ky := by
  rw [ptPreservingPerturbation_eq_pauliVec, ptSymmPauliVec_iff]
  simp

/-- The perturbed $\mathcal{PT}$-symmetric Mandelbrot Hamiltonian
$H_\Delta(k_x, k_y) = H_{\text{unpert}} + \Delta_{\mathcal{PT}}$. -/
def perturbedMandelbrotHam (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  unperturbedMandelbrotHam n r kx ky + ptPreservingPerturbation δx δy δz kx ky

/-- Definitional unfolding of `perturbedMandelbrotHam`. -/
theorem perturbedMandelbrotHam_def (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    perturbedMandelbrotHam n r δx δy δz kx ky =
      unperturbedMandelbrotHam n r kx ky + ptPreservingPerturbation δx δy δz kx ky := by
  rw [perturbedMandelbrotHam.eq_1]

/-- Pauli-vector representation of `perturbedMandelbrotHam`. -/
theorem perturbedMandelbrotHam_eq_pauliVec (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ)
    (kx ky : ℝ) :
    perturbedMandelbrotHam n r δx δy δz kx ky =
      Matrix.pauliVec
        ![(((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re + δx kx ky : ℝ) : ℂ),
          Complex.I * ((r + δy kx ky : ℝ) : ℂ),
          (((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im + δz kx ky : ℝ) : ℂ)] := by
  rw [perturbedMandelbrotHam_def, unperturbedMandelbrotHam_def,
    ptPreservingPerturbation_eq_pauliVec]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `perturbedMandelbrotHam` preserves $\mathcal{PT}$ symmetry (`M.map star = M`). -/
theorem map_star_perturbedMandelbrotHam (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ)
    (kx ky : ℝ) :
    (perturbedMandelbrotHam n r δx δy δz kx ky).map star =
      perturbedMandelbrotHam n r δx δy δz kx ky := by
  rw [perturbedMandelbrotHam_eq_pauliVec, ptSymmPauliVec_iff]
  simp

/-- Real-valued squared energy $E_\Delta(k_x, k_y)^2 =
(\mathrm{Re}\,F + \delta_x)^2 + (\mathrm{Im}\,F + \delta_z)^2 - (r + \delta_y)^2$
of the perturbed $\mathcal{PT}$-symmetric Mandelbrot Hamiltonian. -/
def perturbedMandelbrotSqEnergy (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) : ℝ :=
  ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re + δx kx ky) ^ 2 +
    ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im + δz kx ky) ^ 2 -
    (r + δy kx ky) ^ 2

/-- Definitional unfolding of `perturbedMandelbrotSqEnergy`. -/
theorem perturbedMandelbrotSqEnergy_def (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ)
    (kx ky : ℝ) :
    perturbedMandelbrotSqEnergy n r δx δy δz kx ky =
      ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re + δx kx ky) ^ 2 +
        ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im + δz kx ky) ^ 2 -
        (r + δy kx ky) ^ 2 := by
  rw [perturbedMandelbrotSqEnergy.eq_1]

private theorem pauli_sq_scalar_real (a b c : ℝ) :
    (a : ℂ) ^ 2 + (Complex.I * (b : ℂ)) ^ 2 + (c : ℂ) ^ 2 = ((a ^ 2 + c ^ 2 - b ^ 2 : ℝ) : ℂ) := by
  push_cast
  linear_combination (b : ℂ) ^ 2 * Complex.I_sq

private theorem perturbedMandelbrotSqEnergy_ge_half_norm_sq (n : ℕ) (r : ℝ)
    (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    ‖multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)‖ ^ 2 / 2 -
        (δx kx ky ^ 2 + δz kx ky ^ 2 + (r + δy kx ky) ^ 2) ≤
      perturbedMandelbrotSqEnergy n r δx δy δz kx ky := by
  have hnsq := Complex.sq_norm (multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I))
  rw [Complex.normSq_apply] at hnsq
  have h1 := sq_add_ge_half_sq_sub_sq
    (multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re (δx kx ky)
  have h2 := sq_add_ge_half_sq_sub_sq
    (multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im (δz kx ky)
  rw [perturbedMandelbrotSqEnergy_def]
  nlinarith

/-- Clifford square identity $H_\Delta(k_x, k_y)^2 = E_\Delta(k_x, k_y)^2 I_2$, showing that
the squared energy is real everywhere. -/
theorem perturbedMandelbrotHam_sq (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    perturbedMandelbrotHam n r δx δy δz kx ky * perturbedMandelbrotHam n r δx δy δz kx ky =
      (perturbedMandelbrotSqEnergy n r δx δy δz kx ky : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [perturbedMandelbrotHam_eq_pauliVec, Matrix.pauliVec_sq, perturbedMandelbrotSqEnergy_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [pauli_sq_scalar_real]

/-- Characteristic polynomial of $H_\Delta(k_x, k_y)$. -/
theorem charpoly_perturbedMandelbrotHam (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    (perturbedMandelbrotHam n r δx δy δz kx ky).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (perturbedMandelbrotSqEnergy n r δx δy δz kx ky : ℂ) := by
  rw [perturbedMandelbrotHam_eq_pauliVec, Matrix.charpoly_pauliVec, perturbedMandelbrotSqEnergy_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [pauli_sq_scalar_real]

/-- Exact characterization of defective EP2s of $H_\Delta(k_x, k_y)$: $H_\Delta^2 = 0$ and
$H_\Delta \ne 0$ if and only if $E_\Delta^2 = 0$ and $r + \delta_y(k_x, k_y) \ne 0$. -/
theorem perturbedMandelbrotHam_ep2_iff (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ) (kx ky : ℝ) :
    (perturbedMandelbrotHam n r δx δy δz kx ky *
        perturbedMandelbrotHam n r δx δy δz kx ky = 0 ∧
      perturbedMandelbrotHam n r δx δy δz kx ky ≠ 0) ↔
      perturbedMandelbrotSqEnergy n r δx δy δz kx ky = 0 ∧ r + δy kx ky ≠ 0 := by
  rw [perturbedMandelbrotHam_eq_pauliVec, Matrix.pauliVec_sq_eq_zero_iff, ne_eq,
    Matrix.pauliVec_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [pauli_sq_scalar_real, perturbedMandelbrotSqEnergy_def]
  constructor
  · rintro ⟨hsq, hne⟩
    have hE := Complex.ofReal_eq_zero.mp hsq
    refine ⟨hE, fun hy ↦ hne ?_⟩
    have hsum :
        ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re + δx kx ky) ^ 2 +
          ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im + δz kx ky) ^ 2 = 0 := by
      rw [hy] at hE; linarith
    have hx : (multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re + δx kx ky = 0 := by
      nlinarith
    have hz : (multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im + δz kx ky = 0 := by
      nlinarith
    simp [hx, hy, hz]
  · rintro ⟨hE, hy⟩
    refine ⟨Complex.ofReal_eq_zero.mpr hE, fun ⟨_, hmid, _⟩ ↦ hy ?_⟩
    have hmid' := congr_arg Complex.im hmid
    simpa using hmid'

/-! ### Stability Under Small $\mathcal{PT}$-Preserving Perturbations (Fig. 7) -/

/-- At $(0,0)$, $E_\Delta(0,0)^2 = \delta_x(0,0)^2 + \delta_z(0,0)^2 - (r + \delta_y(0,0))^2$. -/
theorem perturbedMandelbrotSqEnergy_zero (n : ℕ) (r : ℝ) (δx δy δz : ℝ → ℝ → ℝ) :
    perturbedMandelbrotSqEnergy n r δx δy δz 0 0 =
      δx 0 0 ^ 2 + δz 0 0 ^ 2 - (r + δy 0 0) ^ 2 := by
  simp [perturbedMandelbrotSqEnergy_def, multibrotIter_zero (by omega : 1 ≤ 2)]

/-- Intermediate-value existence of a zero of $E_\Delta^2$ along a ray
$(t \cos \theta, t \sin \theta)$ whenever $(0,0)$ lies inside the $\mathcal{PT}$-broken Fermi
surface and $E_\Delta^2 \ge 0$ at some $T > 0$. If $r + \delta_y \ne 0$ there, the crossing is an
authentic defective EP2. -/
theorem exists_perturbedMandelbrotEP2_on_ray_of_pos (n : ℕ) (r θ T : ℝ)
    {δx δy δz : ℝ → ℝ → ℝ}
    (hcx : Continuous fun t : ℝ ↦ δx (t * Real.cos θ) (t * Real.sin θ))
    (hcy : Continuous fun t : ℝ ↦ δy (t * Real.cos θ) (t * Real.sin θ))
    (hcz : Continuous fun t : ℝ ↦ δz (t * Real.cos θ) (t * Real.sin θ))
    (h0 : δx 0 0 ^ 2 + δz 0 0 ^ 2 < (r + δy 0 0) ^ 2) (hT_pos : 0 < T)
    (hT : 0 ≤ perturbedMandelbrotSqEnergy n r δx δy δz (T * Real.cos θ) (T * Real.sin θ)) :
    ∃ t ∈ Set.Ioc 0 T,
      perturbedMandelbrotSqEnergy n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) *
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      (r + δy (t * Real.cos θ) (t * Real.sin θ) ≠ 0 →
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) ≠ 0 ∧
        ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (D : Fin 2 → ℂ),
          perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) =
            P.val * Matrix.diagonal D * P.inv) := by
  let g : ℝ → ℝ := fun t ↦
    perturbedMandelbrotSqEnergy n r δx δy δz (t * Real.cos θ) (t * Real.sin θ)
  have hc_path : Continuous fun t : ℝ ↦
      multibrotIter 2 n (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    simpa using continuous_multibrotIter_line 2 n 0 0 (Real.cos θ) (Real.sin θ)
  have hg_cont : Continuous g := by
    have hre := (Complex.continuous_re.comp hc_path).add hcx
    have him := (Complex.continuous_im.comp hc_path).add hcz
    have hy : Continuous (fun t ↦ r + δy (t * Real.cos θ) (t * Real.sin θ)) :=
      continuous_const.add hcy
    have heq : g = fun t ↦
        ((multibrotIter 2 n (((t * Real.cos θ : ℝ) : ℂ) +
          ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)).re + δx (t * Real.cos θ) (t * Real.sin θ)) ^ 2 +
        ((multibrotIter 2 n (((t * Real.cos θ : ℝ) : ℂ) +
          ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)).im + δz (t * Real.cos θ) (t * Real.sin θ)) ^ 2 -
        (r + δy (t * Real.cos θ) (t * Real.sin θ)) ^ 2 := by
      ext t; exact perturbedMandelbrotSqEnergy_def n r δx δy δz (t * Real.cos θ) (t * Real.sin θ)
    rw [heq]
    exact ((hre.pow 2).add (him.pow 2)).sub (hy.pow 2)
  have hg0 : g 0 < 0 := by
    change perturbedMandelbrotSqEnergy n r δx δy δz (0 * Real.cos θ) (0 * Real.sin θ) < 0
    simp only [zero_mul, perturbedMandelbrotSqEnergy_zero]
    linarith
  obtain ⟨t, ht_mem, ht0⟩ :=
    intermediate_value_Icc hT_pos.le hg_cont.continuousOn ⟨le_of_lt hg0, hT⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 (fun hzero ↦ by rw [← hzero] at ht0; linarith)
  have hsq :
      perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) *
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 := by
    rw [perturbedMandelbrotHam_sq]
    change (g t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0
    rw [ht0, Complex.ofReal_zero, zero_smul]
  refine ⟨t, ⟨ht_pos, ht_mem.2⟩, ht0, hsq, fun hy ↦ ?_⟩
  have hne : perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) ≠ 0 :=
    ((perturbedMandelbrotHam_ep2_iff n r δx δy δz (t * Real.cos θ) (t * Real.sin θ)).mpr
      ⟨ht0, hy⟩).2
  exact ⟨hne, not_diagonalizable_of_sq_eq_zero_of_ne_zero hsq hne⟩

/-- Whenever $n \ge 1$ and $\delta_x, \delta_y, \delta_z$ grow strictly slower than $|F_n|$ along
the ray $(t \cos \theta, t \sin \theta)$, $E_\Delta^2 \to +\infty$ as $t \to +\infty$. -/
theorem tendsto_perturbedMandelbrotSqEnergy_atTop {n : ℕ} (hn : 1 ≤ n) (r θ : ℝ)
    {δx δy δz : ℝ → ℝ → ℝ}
    (hsub : Filter.Tendsto (fun t : ℝ ↦
      (δx (t * Real.cos θ) (t * Real.sin θ) ^ 2 +
        δz (t * Real.cos θ) (t * Real.sin θ) ^ 2 +
        (r + δy (t * Real.cos θ) (t * Real.sin θ)) ^ 2) /
      ‖multibrotIter 2 n
        (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun t : ℝ ↦ perturbedMandelbrotSqEnergy n r δx δy δz (t * Real.cos θ) (t * Real.sin θ))
      Filter.atTop Filter.atTop := by
  have hlower : ∀ᶠ t : ℝ in Filter.atTop,
      t ^ 2 / 4 ≤ perturbedMandelbrotSqEnergy n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) := by
    filter_upwards [Filter.eventually_ge_atTop 2,
      hsub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht2 hrat
    have ht0 : 0 ≤ t := by linarith
    have hnorm_c := norm_ray_complex t θ ht0
    have hc2 : 2 ≤ ‖((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I‖ := by
      rw [hnorm_c]; exact ht2
    have hnorm_F :
        t ≤ ‖multibrotIter 2 n
          (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ := by
      have h := norm_multibrotIter_ge (by omega : 2 ≤ 2) hn hc2
      rwa [hnorm_c] at h
    have hF_pos : 0 < ‖multibrotIter 2 n
        (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      have : 0 < ‖multibrotIter 2 n
          (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ := by linarith
      positivity
    have hbd := (div_lt_iff₀ hF_pos).mp hrat
    have ht_sq : t ^ 2 ≤ ‖multibrotIter 2 n
        (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
      pow_le_pow_left₀ ht0 hnorm_F 2
    have hge := perturbedMandelbrotSqEnergy_ge_half_norm_sq n r δx δy δz
      (t * Real.cos θ) (t * Real.sin θ)
    linarith
  have htend : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / 4) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 4)
  exact Filter.tendsto_atTop_mono' Filter.atTop hlower htend

/-- General ray stability theorem for $n \ge 1$ under sub-leading $\mathcal{PT}$-preserving
perturbations ($\delta_x, \delta_y, \delta_z = o(|F_n|)$ along the ray). -/
theorem exists_perturbedMandelbrotEP2_on_ray_of_subleading {n : ℕ} (hn : 1 ≤ n) (r θ : ℝ)
    {δx δy δz : ℝ → ℝ → ℝ}
    (hcx : Continuous fun t : ℝ ↦ δx (t * Real.cos θ) (t * Real.sin θ))
    (hcy : Continuous fun t : ℝ ↦ δy (t * Real.cos θ) (t * Real.sin θ))
    (hcz : Continuous fun t : ℝ ↦ δz (t * Real.cos θ) (t * Real.sin θ))
    (h0 : δx 0 0 ^ 2 + δz 0 0 ^ 2 < (r + δy 0 0) ^ 2)
    (hsub : Filter.Tendsto (fun t : ℝ ↦
      (δx (t * Real.cos θ) (t * Real.sin θ) ^ 2 +
        δz (t * Real.cos θ) (t * Real.sin θ) ^ 2 +
        (r + δy (t * Real.cos θ) (t * Real.sin θ)) ^ 2) /
      ‖multibrotIter 2 n
        (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      Filter.atTop (nhds 0)) :
    ∃ t : ℝ, 0 < t ∧
      perturbedMandelbrotSqEnergy n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) *
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      (r + δy (t * Real.cos θ) (t * Real.sin θ) ≠ 0 →
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) ≠ 0) := by
  obtain ⟨T0, hT0⟩ :=
    Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
      (tendsto_perturbedMandelbrotSqEnergy_atTop hn r θ hsub) 0)
  let T : ℝ := max 1 T0
  have hET : 0 ≤ perturbedMandelbrotSqEnergy n r δx δy δz (T * Real.cos θ) (T * Real.sin θ) :=
    hT0 T (le_max_right _ _)
  obtain ⟨t, ht, ht0, hsq, hne⟩ :=
    exists_perturbedMandelbrotEP2_on_ray_of_pos n r θ T hcx hcy hcz h0 (by positivity) hET
  exact ⟨t, ht.1, ht0, hsq, fun hy ↦ (hne hy).1⟩

/-- Stability theorem along every ray for $n \ge 1$ under bounded $\mathcal{PT}$-preserving
perturbations. When $r + \delta_y \ne 0$ (e.g. $|\delta_y| < |r|$), every ray hits a
defective EP2. -/
theorem exists_perturbedMandelbrotEP2_on_ray_of_bounded {n : ℕ} (hn : 1 ≤ n) (r θ M : ℝ)
    {δx δy δz : ℝ → ℝ → ℝ}
    (hcx : Continuous fun t : ℝ ↦ δx (t * Real.cos θ) (t * Real.sin θ))
    (hcy : Continuous fun t : ℝ ↦ δy (t * Real.cos θ) (t * Real.sin θ))
    (hcz : Continuous fun t : ℝ ↦ δz (t * Real.cos θ) (t * Real.sin θ))
    (hbx : ∀ x y, |δx x y| ≤ M) (hby : ∀ x y, |δy x y| ≤ M) (hbz : ∀ x y, |δz x y| ≤ M)
    (h0 : δx 0 0 ^ 2 + δz 0 0 ^ 2 < (r + δy 0 0) ^ 2) :
    ∃ t : ℝ, 0 < t ∧
      perturbedMandelbrotSqEnergy n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) *
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      (r + δy (t * Real.cos θ) (t * Real.sin θ) ≠ 0 →
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) ≠ 0) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hbx 0 0)
  let T : ℝ := max 2 (2 * (|r| + M) + 2 * M + 2)
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hnorm_c := norm_ray_complex T θ hT_pos.le
  have hc2 : 2 ≤ ‖((T * Real.cos θ : ℝ) : ℂ) + ((T * Real.sin θ : ℝ) : ℂ) * Complex.I‖ := by
    rw [hnorm_c]; exact hT2
  have hnorm_F :
      T ≤ ‖multibrotIter 2 n
        (((T * Real.cos θ : ℝ) : ℂ) + ((T * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ := by
    have h := norm_multibrotIter_ge (by omega : 2 ≤ 2) hn hc2
    rwa [hnorm_c] at h
  have hF_sq : T ^ 2 ≤ ‖multibrotIter 2 n
      (((T * Real.cos θ : ℝ) : ℂ) + ((T * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
    pow_le_pow_left₀ hT_pos.le hnorm_F 2
  have hx_le : δx (T * Real.cos θ) (T * Real.sin θ) ^ 2 ≤ M ^ 2 := by
    have := abs_le.mp (hbx (T * Real.cos θ) (T * Real.sin θ)); nlinarith
  have hz_le : δz (T * Real.cos θ) (T * Real.sin θ) ^ 2 ≤ M ^ 2 := by
    have := abs_le.mp (hbz (T * Real.cos θ) (T * Real.sin θ)); nlinarith
  have hy_le : (r + δy (T * Real.cos θ) (T * Real.sin θ)) ^ 2 ≤ (|r| + M) ^ 2 := by
    have htri : |r + δy (T * Real.cos θ) (T * Real.sin θ)| ≤ |r| + M :=
      le_trans (abs_add_le _ _) (add_le_add le_rfl (hby _ _))
    have := abs_le.mp htri; nlinarith [abs_nonneg r]
  have hT_big : 2 * (|r| + M) + 2 * M + 2 ≤ T := le_max_right _ _
  have hge := perturbedMandelbrotSqEnergy_ge_half_norm_sq n r δx δy δz
    (T * Real.cos θ) (T * Real.sin θ)
  have hET : 0 ≤ perturbedMandelbrotSqEnergy n r δx δy δz (T * Real.cos θ) (T * Real.sin θ) := by
    have hTsq : 2 * M ^ 2 + (|r| + M) ^ 2 ≤ T ^ 2 / 2 := by nlinarith [abs_nonneg r]
    linarith
  obtain ⟨t, ht, ht0, hsq, hne⟩ :=
    exists_perturbedMandelbrotEP2_on_ray_of_pos n r θ T hcx hcy hcz h0 hT_pos hET
  exact ⟨t, ht.1, ht0, hsq, fun hy ↦ (hne hy).1⟩

/-- Stability theorem along every ray for $n \ge 2$ under $\mathcal{PT}$-preserving perturbations
with at most linear growth $|\delta_i(x, y)| \le A + B (|x| + |y|)$ (covering all affine
perturbations). -/
theorem exists_perturbedMandelbrotEP2_on_ray_of_linear_growth {n : ℕ} (hn : 2 ≤ n)
    (r θ A B : ℝ) {δx δy δz : ℝ → ℝ → ℝ}
    (hcx : Continuous fun t : ℝ ↦ δx (t * Real.cos θ) (t * Real.sin θ))
    (hcy : Continuous fun t : ℝ ↦ δy (t * Real.cos θ) (t * Real.sin θ))
    (hcz : Continuous fun t : ℝ ↦ δz (t * Real.cos θ) (t * Real.sin θ))
    (hbx : ∀ x y, |δx x y| ≤ A + B * (|x| + |y|))
    (hby : ∀ x y, |δy x y| ≤ A + B * (|x| + |y|))
    (hbz : ∀ x y, |δz x y| ≤ A + B * (|x| + |y|))
    (h0 : δx 0 0 ^ 2 + δz 0 0 ^ 2 < (r + δy 0 0) ^ 2) :
    ∃ t : ℝ, 0 < t ∧
      perturbedMandelbrotSqEnergy n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) *
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      (r + δy (t * Real.cos θ) (t * Real.sin θ) ≠ 0 →
        perturbedMandelbrotHam n r δx δy δz (t * Real.cos θ) (t * Real.sin θ) ≠ 0) := by
  have hA0 : 0 ≤ A := by simpa using le_trans (abs_nonneg _) (hbx 0 0)
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  let B' : ℝ := max B 0
  let T : ℝ := max 2 (5 * (|r| + A + 2 * B' + 2))
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hnorm_c := norm_ray_complex T θ hT_pos.le
  have hc2 : 2 ≤ ‖((T * Real.cos θ : ℝ) : ℂ) + ((T * Real.sin θ : ℝ) : ℂ) * Complex.I‖ := by
    rw [hnorm_c]; exact hT2
  have hnorm_F :
      T ^ 2 / 2 ≤ ‖multibrotIter 2 n
        (((T * Real.cos θ : ℝ) : ℂ) + ((T * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ := by
    have h := norm_multibrotIter_ge_half_sq (by omega : 2 ≤ 2) hn hc2
    rwa [hnorm_c] at h
  have hF_sq : T ^ 4 / 4 ≤ ‖multibrotIter 2 n
      (((T * Real.cos θ : ℝ) : ℂ) + ((T * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ T ^ 2 / 2) hnorm_F 2
    linarith
  have habs_ray : |T * Real.cos θ| + |T * Real.sin θ| ≤ 2 * T := by
    rw [abs_mul, abs_mul, abs_of_pos hT_pos]
    nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
  have hlin : ∀ f : ℝ → ℝ → ℝ, (∀ x y, |f x y| ≤ A + B * (|x| + |y|)) →
      |f (T * Real.cos θ) (T * Real.sin θ)| ≤ (A + 2 * B') * T := fun f hbf ↦ by
    have h1 := hbf (T * Real.cos θ) (T * Real.sin θ)
    have h2 : B * (|T * Real.cos θ| + |T * Real.sin θ|) ≤ B' * (2 * T) :=
      mul_le_mul (le_max_left _ _) habs_ray (by positivity) hB0
    have hA_le : A ≤ A * T := le_mul_of_one_le_right hA0 (by linarith)
    linarith
  have hx_le : δx (T * Real.cos θ) (T * Real.sin θ) ^ 2 ≤ ((A + 2 * B') * T) ^ 2 := by
    have := abs_le.mp (hlin δx hbx); nlinarith [mul_nonneg (by linarith : 0 ≤ A + 2 * B') hT_pos.le]
  have hz_le : δz (T * Real.cos θ) (T * Real.sin θ) ^ 2 ≤ ((A + 2 * B') * T) ^ 2 := by
    have := abs_le.mp (hlin δz hbz); nlinarith [mul_nonneg (by linarith : 0 ≤ A + 2 * B') hT_pos.le]
  have hy_le :
      (r + δy (T * Real.cos θ) (T * Real.sin θ)) ^ 2 ≤ ((|r| + A + 2 * B') * T) ^ 2 := by
    have hr_le : |r| ≤ |r| * T := le_mul_of_one_le_right (abs_nonneg r) (by linarith)
    have htri : |r + δy (T * Real.cos θ) (T * Real.sin θ)| ≤ (|r| + A + 2 * B') * T := by
      have := le_trans (abs_add_le _ _) (add_le_add hr_le (hlin δy hby))
      linarith
    have := abs_le.mp htri
    nlinarith [mul_nonneg (by linarith [abs_nonneg r] : 0 ≤ |r| + A + 2 * B') hT_pos.le]
  set C : ℝ := |r| + A + 2 * B'
  have hC0 : 0 ≤ C := by linarith [abs_nonneg r]
  have hT_gt : 5 * C ≤ T := by have := le_max_right 2 (5 * (|r| + A + 2 * B' + 2)); linarith
  have hAC_sq : ((A + 2 * B') * T) ^ 2 ≤ (C * T) ^ 2 := by
    have hAC_le : (A + 2 * B') * T ≤ C * T :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg r]) hT_pos.le
    nlinarith [mul_nonneg (by linarith : 0 ≤ A + 2 * B') hT_pos.le]
  have hC_sq : 25 * C ^ 2 ≤ T ^ 2 := by nlinarith
  have hquart : 3 * (C * T) ^ 2 ≤ T ^ 4 / 8 := by nlinarith [sq_nonneg T]
  have hge := perturbedMandelbrotSqEnergy_ge_half_norm_sq n r δx δy δz
    (T * Real.cos θ) (T * Real.sin θ)
  have hET : 0 ≤ perturbedMandelbrotSqEnergy n r δx δy δz (T * Real.cos θ) (T * Real.sin θ) := by
    linarith
  obtain ⟨t, ht, ht0, hsq, hne⟩ :=
    exists_perturbedMandelbrotEP2_on_ray_of_pos n r θ T hcx hcy hcz h0 hT_pos hET
  exact ⟨t, ht.1, ht0, hsq, fun hy ↦ (hne hy).1⟩

/-! ### Fig. 7(a) Affine Family, $\sigma^y$ Convention, and Fig. 7(b)–(d) Constant Shifts -/

/-- The $\mathcal{PT}$-symmetric affine perturbation family of Fig. 7(a):
$10^{-1}(\alpha_0 + \beta_0 k_x + \gamma_0 k_y)\sigma^x +
i\,10^{-1}(\alpha_1 + \beta_1 k_x + \gamma_1 k_y)\sigma^y +
10^{-1}(\alpha_2 + \beta_2 k_x + \gamma_2 k_y)\sigma^z$. -/
noncomputable def affinePTPerturbation (α β γ : Fin 3 → ℝ) (kx ky : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ptPreservingPerturbation
    (fun x y ↦ (10 : ℝ)⁻¹ * (α 0 + β 0 * x + γ 0 * y))
    (fun x y ↦ (10 : ℝ)⁻¹ * (α 1 + β 1 * x + γ 1 * y))
    (fun x y ↦ (10 : ℝ)⁻¹ * (α 2 + β 2 * x + γ 2 * y)) kx ky

/-- Definitional unfolding of `affinePTPerturbation`. -/
theorem affinePTPerturbation_def (α β γ : Fin 3 → ℝ) (kx ky : ℝ) :
    affinePTPerturbation α β γ kx ky =
      ptPreservingPerturbation
        (fun x y ↦ (10 : ℝ)⁻¹ * (α 0 + β 0 * x + γ 0 * y))
        (fun x y ↦ (10 : ℝ)⁻¹ * (α 1 + β 1 * x + γ 1 * y))
        (fun x y ↦ (10 : ℝ)⁻¹ * (α 2 + β 2 * x + γ 2 * y)) kx ky := by
  rw [affinePTPerturbation.eq_1]

/-- The literal real-coefficient sum $10^{-1}(\alpha_i + \beta_i k_x + \gamma_i k_y)\sigma^i$
as written in Fig. 7(a) and line 526 (without the imaginary factor $i$ on $\sigma^y$). -/
noncomputable def literalAffinePerturbation (α β γ : Fin 3 → ℝ) (kx ky : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.pauliVec
    ![(((10 : ℝ)⁻¹ * (α 0 + β 0 * kx + γ 0 * ky) : ℝ) : ℂ),
      (((10 : ℝ)⁻¹ * (α 1 + β 1 * kx + γ 1 * ky) : ℝ) : ℂ),
      (((10 : ℝ)⁻¹ * (α 2 + β 2 * kx + γ 2 * ky) : ℝ) : ℂ)]

/-- Definitional unfolding of `literalAffinePerturbation`. -/
theorem literalAffinePerturbation_def (α β γ : Fin 3 → ℝ) (kx ky : ℝ) :
    literalAffinePerturbation α β γ kx ky =
      Matrix.pauliVec
        ![(((10 : ℝ)⁻¹ * (α 0 + β 0 * kx + γ 0 * ky) : ℝ) : ℂ),
          (((10 : ℝ)⁻¹ * (α 1 + β 1 * kx + γ 1 * ky) : ℝ) : ℂ),
          (((10 : ℝ)⁻¹ * (α 2 + β 2 * kx + γ 2 * ky) : ℝ) : ℂ)] := by
  rw [literalAffinePerturbation.eq_1]

/-- `literalAffinePerturbation` preserves $\mathcal{PT}$ symmetry (`M.map star = M`) iff the
$\sigma^y$ coefficient vanishes; hence the $\mathcal{PT}$-preserving perturbation plotted in
Fig. 7(a) carries $i$ on $\sigma^y$ as in `affinePTPerturbation`. -/
theorem map_star_literalAffinePerturbation_iff (α β γ : Fin 3 → ℝ) (kx ky : ℝ) :
    (literalAffinePerturbation α β γ kx ky).map star = literalAffinePerturbation α β γ kx ky ↔
      α 1 + β 1 * kx + γ 1 * ky = 0 := by
  rw [literalAffinePerturbation_def, ptSymmPauliVec_iff]
  simp

/-- Whenever $r \ne 0$ and $\alpha_1 + \beta_1 k_x + \gamma_1 k_y \ne 0$, the literal printed
perturbation `literalAffinePerturbation` gaps out all EPs of `unperturbedMandelbrotHam`:
$H^2 \ne 0$. -/
theorem literalAffinePerturbation_ep_gapped (n : ℕ) {r : ℝ} (hr : r ≠ 0) (α β γ : Fin 3 → ℝ)
    {kx ky : ℝ} (h1 : α 1 + β 1 * kx + γ 1 * ky ≠ 0) :
    let H := unperturbedMandelbrotHam n r kx ky + literalAffinePerturbation α β γ kx ky
    H * H ≠ 0 := by
  intro H hsq
  let d : Fin 3 → ℂ := ![((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re +
      (10 : ℝ)⁻¹ * (α 0 + β 0 * kx + γ 0 * ky) : ℝ),
    ((10 : ℝ)⁻¹ * (α 1 + β 1 * kx + γ 1 * ky) : ℝ) + Complex.I * (r : ℂ),
    ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im +
      (10 : ℝ)⁻¹ * (α 2 + β 2 * kx + γ 2 * ky) : ℝ)]
  have hH : H = Matrix.pauliVec d := by
    simp only [H, unperturbedMandelbrotHam, literalAffinePerturbation, Matrix.pauliVec]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d] <;> ring
  rw [hH, Matrix.pauliVec_sq_eq_zero_iff] at hsq
  have him := congrArg Complex.im hsq
  have him_eq : (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2).im =
      2 * ((10 : ℝ)⁻¹ * (α 1 + β 1 * kx + γ 1 * ky)) * r := by simp [d, pow_two]; ring
  rw [him_eq, Complex.zero_im] at him
  exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (by norm_num : (10 : ℝ)⁻¹ ≠ 0) h1))
    hr him

/-- Unconditional existence of authentic defective EP2s in `Set.Ioo 0 3` along every ray for
the Fig. 7(a) $\mathcal{PT}$-symmetric affine model with $r = 2$, $n \ge 2$, and
$\alpha_i, \beta_i, \gamma_i \in [0, 1]$. -/
theorem exists_affinePT_ep2_on_ray {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (α β γ : Fin 3 → ℝ)
    (hα : ∀ i, α i ∈ Set.Icc 0 1) (hβ : ∀ i, β i ∈ Set.Icc 0 1) (hγ : ∀ i, γ i ∈ Set.Icc 0 1) :
    ∃ t ∈ Set.Ioo 0 3,
      let H := unperturbedMandelbrotHam n 2 (t * Real.cos θ) (t * Real.sin θ) +
        affinePTPerturbation α β γ (t * Real.cos θ) (t * Real.sin θ)
      H * H = 0 ∧ H ≠ 0 ∧
        ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (D : Fin 2 → ℂ),
          H = P.val * Matrix.diagonal D * P.inv := by
  let δx : ℝ → ℝ → ℝ := fun x y ↦ (10 : ℝ)⁻¹ * (α 0 + β 0 * x + γ 0 * y)
  let δy : ℝ → ℝ → ℝ := fun x y ↦ (10 : ℝ)⁻¹ * (α 1 + β 1 * x + γ 1 * y)
  let δz : ℝ → ℝ → ℝ := fun x y ↦ (10 : ℝ)⁻¹ * (α 2 + β 2 * x + γ 2 * y)
  have hcont : ∀ a b c : ℝ,
      Continuous fun t : ℝ ↦ (10 : ℝ)⁻¹ * (a + b * (t * Real.cos θ) + c * (t * Real.sin θ)) :=
    fun a b c ↦ continuous_const.mul ((continuous_const.add (continuous_const.mul
      (continuous_id.mul continuous_const))).add
      (continuous_const.mul (continuous_id.mul continuous_const)))
  have hbd : ∀ i : Fin 3, ∀ t : ℝ, t ∈ Set.Icc 0 3 →
      |(10 : ℝ)⁻¹ * (α i + β i * (t * Real.cos θ) + γ i * (t * Real.sin θ))| ≤ 7 / 10 := by
    intro i t ht
    have htri : |α i + β i * (t * Real.cos θ) + γ i * (t * Real.sin θ)| ≤
        |α i| + |β i| * |t * Real.cos θ| + |γ i| * |t * Real.sin θ| := by
      calc |α i + β i * (t * Real.cos θ) + γ i * (t * Real.sin θ)|
          ≤ |α i + β i * (t * Real.cos θ)| + |γ i * (t * Real.sin θ)| := abs_add_le _ _
        _ ≤ |α i| + |β i * (t * Real.cos θ)| + |γ i * (t * Real.sin θ)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |α i| + |β i| * |t * Real.cos θ| + |γ i| * |t * Real.sin θ| := by
            rw [abs_mul (β i), abs_mul (γ i)]
    have hαi := hα i; have hβi := hβ i; have hγi := hγ i
    have hcos : |t * Real.cos θ| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [Real.abs_cos_le_one θ, ht.1, ht.2]
    have hsin : |t * Real.sin θ| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [Real.abs_sin_le_one θ, ht.1, ht.2]
    have hcos0 : 0 ≤ |t * Real.cos θ| := abs_nonneg _
    have hsin0 : 0 ≤ |t * Real.sin θ| := abs_nonneg _
    have hsum : |α i| + |β i| * |t * Real.cos θ| + |γ i| * |t * Real.sin θ| ≤ 7 := by
      rw [abs_of_nonneg hαi.1, abs_of_nonneg hβi.1, abs_of_nonneg hγi.1]
      nlinarith [hαi.1, hαi.2, hβi.1, hβi.2, hγi.1, hγi.2, hcos, hsin, hcos0, hsin0]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (10 : ℝ)⁻¹)]
    linarith
  have h0 : δx 0 0 ^ 2 + δz 0 0 ^ 2 < (2 + δy 0 0) ^ 2 := by
    have hα0 := hα 0; have hα1 := hα 1; have hα2 := hα 2
    dsimp [δx, δy, δz]; nlinarith [hα0.1, hα0.2, hα1.1, hα1.2, hα2.1, hα2.2]
  have hnorm_c := norm_ray_complex 3 θ (by norm_num)
  have hc2 : 2 ≤ ‖((3 * Real.cos θ : ℝ) : ℂ) + ((3 * Real.sin θ : ℝ) : ℂ) * Complex.I‖ := by
    rw [hnorm_c]; norm_num
  have hnorm_F :
      (9 : ℝ) / 2 ≤ ‖multibrotIter 2 n
        (((3 * Real.cos θ : ℝ) : ℂ) + ((3 * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ := by
    have h := norm_multibrotIter_ge_half_sq (by omega : 2 ≤ 2) hn hc2
    rw [hnorm_c] at h; linarith
  have hF_sq : (81 : ℝ) / 4 ≤ ‖multibrotIter 2 n
      (((3 * Real.cos θ : ℝ) : ℂ) + ((3 * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 2) hnorm_F 2
    linarith
  have h3_pos : 0 < perturbedMandelbrotSqEnergy n 2 δx δy δz (3 * Real.cos θ) (3 * Real.sin θ) := by
    have hx3 := abs_le.mp (hbd 0 3 ⟨by norm_num, le_rfl⟩)
    have hy3 := abs_le.mp (hbd 1 3 ⟨by norm_num, le_rfl⟩)
    have hz3 := abs_le.mp (hbd 2 3 ⟨by norm_num, le_rfl⟩)
    have hge := perturbedMandelbrotSqEnergy_ge_half_norm_sq n 2 δx δy δz
      (3 * Real.cos θ) (3 * Real.sin θ)
    dsimp only [δx, δy, δz] at *; nlinarith
  obtain ⟨t, ht_mem, ht0, hsq, hnd⟩ :=
    exists_perturbedMandelbrotEP2_on_ray_of_pos n 2 θ 3
      (hcont (α 0) (β 0) (γ 0)) (hcont (α 1) (β 1) (γ 1)) (hcont (α 2) (β 2) (γ 2))
      h0 (by norm_num) h3_pos.le
  have hy_ne : 2 + δy (t * Real.cos θ) (t * Real.sin θ) ≠ 0 := by
    have hyb := abs_le.mp (hbd 1 t ⟨ht_mem.1.le, ht_mem.2⟩)
    dsimp only [δy] at *; linarith
  have ht_lt : t < 3 := by
    refine lt_of_le_of_ne ht_mem.2 fun ht3 ↦ ?_
    rw [ht3] at ht0
    linarith
  obtain ⟨hne, hnotdiag⟩ := hnd hy_ne
  exact ⟨t, ⟨ht_mem.1, ht_lt⟩, hsq, hne, hnotdiag⟩

/-- Constant $\mathcal{PT}$-preserving shift perturbation $\delta \sigma^x$ of Fig. 7(b)–(d). -/
def constShiftPerturbation (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (δ : ℂ) • Matrix.pauliXFin ℂ

/-- Definitional unfolding of `constShiftPerturbation`. -/
theorem constShiftPerturbation_def (δ : ℝ) :
    constShiftPerturbation δ = (δ : ℂ) • Matrix.pauliXFin ℂ := by
  rw [constShiftPerturbation.eq_1]

/-- Constant-shift perturbed Mandelbrot Hamiltonian $H_\delta = H_0 + \delta \sigma^x$. -/
def constShiftMandelbrotHam (n : ℕ) (r δ kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  unperturbedMandelbrotHam n r kx ky + constShiftPerturbation δ

/-- `constShiftMandelbrotHam` is an instance of `perturbedMandelbrotHam`. -/
theorem constShiftMandelbrotHam_eq_perturbed (n : ℕ) (r δ kx ky : ℝ) :
    constShiftMandelbrotHam n r δ kx ky =
      perturbedMandelbrotHam n r (fun _ _ ↦ δ) (fun _ _ ↦ 0) (fun _ _ ↦ 0) kx ky := by
  rw [constShiftMandelbrotHam.eq_1, constShiftPerturbation_def, perturbedMandelbrotHam_def,
    ptPreservingPerturbation_def]
  simp

/-- Squared energy $E_\delta(k_x, k_y)^2 = (\mathrm{Re}\,F + \delta)^2 + (\mathrm{Im}\,F)^2 - r^2$
under constant shift $\delta \sigma^x$. -/
def constShiftMandelbrotSqEnergy (n : ℕ) (r δ kx ky : ℝ) : ℝ :=
  ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re + δ) ^ 2 +
    ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im) ^ 2 - r ^ 2

/-- Definitional unfolding of `constShiftMandelbrotSqEnergy`. -/
theorem constShiftMandelbrotSqEnergy_def (n : ℕ) (r δ kx ky : ℝ) :
    constShiftMandelbrotSqEnergy n r δ kx ky =
      ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re + δ) ^ 2 +
        ((multibrotIter 2 n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im) ^ 2 - r ^ 2 := by
  rw [constShiftMandelbrotSqEnergy.eq_1]

/-- At the origin $(0,0)$, $E_\delta(0,0)^2 = \delta^2 - r^2$. -/
theorem constShiftMandelbrotSqEnergy_zero (n : ℕ) (r δ : ℝ) :
    constShiftMandelbrotSqEnergy n r δ 0 0 = δ ^ 2 - r ^ 2 := by
  simp [constShiftMandelbrotSqEnergy_def, multibrotIter_zero (by omega : 1 ≤ 2)]

/-- The origin $(0,0)$ lies strictly inside the Fermi surface ($E_\delta(0,0)^2 < 0$) if and only
if $|\delta| < |r|$ (e.g., $\delta = 1, 1.5$ with $r = 2$ in Fig. 7(b)–(c)). -/
theorem constShiftMandelbrotSqEnergy_zero_lt_zero_iff (n : ℕ) (r δ : ℝ) :
    constShiftMandelbrotSqEnergy n r δ 0 0 < 0 ↔ |δ| < |r| := by
  rw [constShiftMandelbrotSqEnergy_zero, sub_lt_zero, sq_lt_sq]

/-- The origin $(0,0)$ is gapped out of the Fermi surface ($E_\delta(0,0)^2 > 0$) if and only if
$|r| < |\delta|$ (e.g., $\delta = 5$ with $r = 2$ in Fig. 7(d)). -/
theorem constShiftMandelbrotSqEnergy_zero_gt_zero_iff (n : ℕ) (r δ : ℝ) :
    0 < constShiftMandelbrotSqEnergy n r δ 0 0 ↔ |r| < |δ| := by
  rw [constShiftMandelbrotSqEnergy_zero, sub_pos, sq_lt_sq]

/-- Explicit Fig. 7(b)–(d) values at $(0,0)$ for $r = 2$. -/
theorem constShiftMandelbrotSqEnergy_fig7_values (n : ℕ) :
    constShiftMandelbrotSqEnergy n 2 1 0 0 = -3 ∧
      constShiftMandelbrotSqEnergy n 2 (3 / 2) 0 0 = -(7 / 4) ∧
      constShiftMandelbrotSqEnergy n 2 5 0 0 = 21 := by
  simp only [constShiftMandelbrotSqEnergy_zero]; norm_num

/-- Whenever $|\delta| < |r|$ and $n \ge 1$, the origin remains inside the Fermi surface and
every ray from $(0,0)$ hits an authentic defective EP2 of `constShiftMandelbrotHam`. -/
theorem exists_constShiftMandelbrotEP2_on_ray_of_small {n : ℕ} (hn : 1 ≤ n) {r δ : ℝ}
    (hδ : |δ| < |r|) (θ : ℝ) :
    ∃ t : ℝ, 0 < t ∧
      constShiftMandelbrotSqEnergy n r δ (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      constShiftMandelbrotHam n r δ (t * Real.cos θ) (t * Real.sin θ) *
        constShiftMandelbrotHam n r δ (t * Real.cos θ) (t * Real.sin θ) = 0 ∧
      constShiftMandelbrotHam n r δ (t * Real.cos θ) (t * Real.sin θ) ≠ 0 := by
  have hr0 : r ≠ 0 := fun hr ↦ by rw [hr, abs_zero] at hδ; linarith [abs_nonneg δ]
  have h0 : δ ^ 2 + (0 : ℝ) ^ 2 < (r + 0) ^ 2 := by have := sq_lt_sq.mpr hδ; linarith
  obtain ⟨t, ht, ht0, hsq, hne⟩ :=
    exists_perturbedMandelbrotEP2_on_ray_of_bounded hn r θ |δ|
      (δx := fun _ _ ↦ δ) (δy := fun _ _ ↦ 0) (δz := fun _ _ ↦ 0)
      continuous_const continuous_const continuous_const
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) h0
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · simpa [constShiftMandelbrotSqEnergy.eq_1, perturbedMandelbrotSqEnergy_def] using ht0
  · simpa [constShiftMandelbrotHam_eq_perturbed] using hsq
  · simpa [constShiftMandelbrotHam_eq_perturbed] using hne (by simpa using hr0)

/-- For every $n \ge 1$, $r \ne 0$, and shift $\delta \in \mathbb{R}$ (including $|\delta| > |r|$
such as $\delta = 5, r = 2$ in Fig. 7(d)), there exists a complex root $c_*$ of
$F_n(c_*, 2) = -\delta$ inside a non-empty Fermi-surface pocket ($E_\delta(c_*)^2 = -r^2 < 0$),
and every ray from $c_*$ meets an authentic defective, non-diagonalizable EP2. -/
theorem exists_root_constShift_and_pocket {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ≠ 0) (δ : ℝ) :
    ∃ cstar : ℂ,
      multibrotIter 2 n cstar = -(δ : ℂ) ∧
      constShiftMandelbrotSqEnergy n r δ cstar.re cstar.im = -(r ^ 2) ∧
      constShiftMandelbrotSqEnergy n r δ cstar.re cstar.im < 0 ∧
      ∀ θ : ℝ, ∃ t : ℝ, 0 < t ∧
        constShiftMandelbrotSqEnergy n r δ
          (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) = 0 ∧
        constShiftMandelbrotHam n r δ
          (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) *
          constShiftMandelbrotHam n r δ
            (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) = 0 ∧
        constShiftMandelbrotHam n r δ
          (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) ≠ 0 ∧
        ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (D : Fin 2 → ℂ),
          constShiftMandelbrotHam n r δ
            (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) =
            P.val * Matrix.diagonal D * P.inv := by
  obtain ⟨cstar, hcstar⟩ := exists_multibrotIter_eq (by omega : 1 ≤ 2) hn (-(δ : ℂ))
  have hcstar_eq : (cstar.re : ℂ) + (cstar.im : ℂ) * Complex.I = cstar := by
    simpa [mul_comm] using Complex.re_add_im cstar
  have hE0 : constShiftMandelbrotSqEnergy n r δ cstar.re cstar.im = -(r ^ 2) := by
    simp [constShiftMandelbrotSqEnergy.eq_1, hcstar_eq, hcstar]
  have hE0_lt : constShiftMandelbrotSqEnergy n r δ cstar.re cstar.im < 0 := by
    rw [hE0]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero hr)
  refine ⟨cstar, hcstar, hE0, hE0_lt, fun θ ↦ ?_⟩
  let R : ℝ := 2 * |r| + 2 * |δ| + 2
  let T : ℝ := ‖cstar‖ + R
  have hR_ge2 : 2 ≤ R := by linarith [abs_nonneg r, abs_nonneg δ]
  have hT_pos : 0 < T := by linarith [norm_nonneg cstar]
  let cT : ℂ := ((cstar.re + T * Real.cos θ : ℝ) : ℂ) +
    ((cstar.im + T * Real.sin θ : ℝ) : ℂ) * Complex.I
  have hcT_eq : cT = cstar + (((T * Real.cos θ : ℝ) : ℂ) +
      ((T * Real.sin θ : ℝ) : ℂ) * Complex.I) := by apply Complex.ext <;> simp [cT]
  have hnorm_cT : R ≤ ‖cT‖ := by
    have hsub : ((T * Real.cos θ : ℝ) : ℂ) + ((T * Real.sin θ : ℝ) : ℂ) * Complex.I =
        cT - cstar := by rw [hcT_eq]; ring
    have htri := norm_sub_le cT cstar
    rw [← hsub, norm_ray_complex T θ hT_pos.le] at htri
    dsimp [T] at htri; linarith
  have hnorm_F : R ≤ ‖multibrotIter 2 n cT‖ :=
    le_trans hnorm_cT (norm_multibrotIter_ge (by omega : 2 ≤ 2) hn (le_trans hR_ge2 hnorm_cT))
  have hF_sq : R ^ 2 ≤ ‖multibrotIter 2 n cT‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hnorm_F 2
  have hET : 0 ≤ constShiftMandelbrotSqEnergy n r δ
      (cstar.re + T * Real.cos θ) (cstar.im + T * Real.sin θ) := by
    have hge := perturbedMandelbrotSqEnergy_ge_half_norm_sq n r (fun _ _ ↦ δ) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (cstar.re + T * Real.cos θ) (cstar.im + T * Real.sin θ)
    have hR_bd : 2 * δ ^ 2 + 2 * r ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs δ, ← sq_abs r]; dsimp [R]; nlinarith [abs_nonneg r, abs_nonneg δ]
    have hEq : constShiftMandelbrotSqEnergy n r δ (cstar.re + T * Real.cos θ)
        (cstar.im + T * Real.sin θ) = perturbedMandelbrotSqEnergy n r (fun _ _ ↦ δ)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (cstar.re + T * Real.cos θ) (cstar.im + T * Real.sin θ) := by
      simp [constShiftMandelbrotSqEnergy.eq_1, perturbedMandelbrotSqEnergy_def]
    rw [hEq]; dsimp [cT] at hF_sq; linarith
  let g : ℝ → ℝ := fun t ↦
    constShiftMandelbrotSqEnergy n r δ (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ)
  have hc_path := continuous_multibrotIter_line 2 n cstar.re cstar.im (Real.cos θ) (Real.sin θ)
  have hg_cont : Continuous g :=
    ((((Complex.continuous_re.comp hc_path).add continuous_const).pow 2).add
      ((Complex.continuous_im.comp hc_path).pow 2)).sub continuous_const
  obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc hT_pos.le hg_cont.continuousOn
    ⟨le_of_lt (by simpa [g] using hE0_lt), hET⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun hz ↦ by
    rw [← hz] at ht0
    have hg0 : g 0 = -(r ^ 2) := by simpa [g] using hE0
    have := sq_pos_of_ne_zero hr
    linarith
  have hE_p : perturbedMandelbrotSqEnergy n r (fun _ _ ↦ δ) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) = 0 := by
    simpa [perturbedMandelbrotSqEnergy_def, constShiftMandelbrotSqEnergy.eq_1, g] using ht0
  have hsq :
      constShiftMandelbrotHam n r δ (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) *
        constShiftMandelbrotHam n r δ
          (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) = 0 := by
    rw [constShiftMandelbrotHam_eq_perturbed, perturbedMandelbrotHam_sq, hE_p, Complex.ofReal_zero,
      zero_smul]
  have hne :
      constShiftMandelbrotHam n r δ
        (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ) ≠ 0 := by
    rw [constShiftMandelbrotHam_eq_perturbed]
    exact ((perturbedMandelbrotHam_ep2_iff n r (fun _ _ ↦ δ) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (cstar.re + t * Real.cos θ) (cstar.im + t * Real.sin θ)).mpr ⟨hE_p, by simpa using hr⟩).2
  exact ⟨t, ht_pos, ht0, hsq, hne, not_diagonalizable_of_sq_eq_zero_of_ne_zero hsq hne⟩

/-! ### Symmetry-Breaking Perturbation & Complete EP Gapping (Appendix A.2, Eqs. A18–A19) -/

/-- Symmetry-broken two-band Hamiltonian (Appendix A.2, lines 528–535, generalizing $d = 2$ in
Eqs. (A18)–(A19)): $H_\epsilon = \mathrm{Re}[F_n(k_x + i k_y, d)]\sigma^x +
(\epsilon + i r)\sigma^y + \mathrm{Im}[F_n(k_x + i k_y, d)]\sigma^z$. -/
def symmetryBreakingPerturbedHam (d n : ℕ) (r ε kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.pauliVec
    ![((multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re : ℂ),
      (ε : ℂ) + Complex.I * (r : ℂ),
      ((multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im : ℂ)]

/-- Definitional unfolding of `symmetryBreakingPerturbedHam`. -/
theorem symmetryBreakingPerturbedHam_def (d n : ℕ) (r ε kx ky : ℝ) :
    symmetryBreakingPerturbedHam d n r ε kx ky =
      Matrix.pauliVec
        ![((multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re : ℂ),
          (ε : ℂ) + Complex.I * (r : ℂ),
          ((multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im : ℂ)] := by
  rw [symmetryBreakingPerturbedHam.eq_1]

/-- For $d = 2$, `symmetryBreakingPerturbedHam` equals `unperturbedMandelbrotHam + ε • σ^y`. -/
theorem symmetryBreakingPerturbedHam_two_eq_add (n : ℕ) (r ε kx ky : ℝ) :
    symmetryBreakingPerturbedHam 2 n r ε kx ky =
      unperturbedMandelbrotHam n r kx ky + (ε : ℂ) • Matrix.pauliYFin := by
  rw [symmetryBreakingPerturbedHam_def, unperturbedMandelbrotHam_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `symmetryBreakingPerturbedHam` is $\mathcal{PT}$-symmetric if and only if $\epsilon = 0$. -/
theorem map_star_symmetryBreakingPerturbedHam_iff (d n : ℕ) (r ε kx ky : ℝ) :
    (symmetryBreakingPerturbedHam d n r ε kx ky).map star =
      symmetryBreakingPerturbedHam d n r ε kx ky ↔ ε = 0 := by
  rw [symmetryBreakingPerturbedHam_def, ptSymmPauliVec_iff]; simp

/-- Any nonzero real perturbation $\epsilon \sigma^y$ breaks $\mathcal{PT}$ symmetry. -/
theorem map_star_symmetryBreakingPerturbedHam_ne (d n : ℕ) (r : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (kx ky : ℝ) :
    (symmetryBreakingPerturbedHam d n r ε kx ky).map star ≠
      symmetryBreakingPerturbedHam d n r ε kx ky := by
  rw [ne_eq, map_star_symmetryBreakingPerturbedHam_iff]; exact hε

private theorem complex_sq_symmetry_breaking (a b r ε : ℝ) :
    (a : ℂ) ^ 2 + ((ε : ℂ) + Complex.I * (r : ℂ)) ^ 2 + (b : ℂ) ^ 2 =
      ((a ^ 2 + b ^ 2 + ε ^ 2 - r ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * ε * r : ℝ) : ℂ) := by
  push_cast
  linear_combination (r : ℂ) ^ 2 * Complex.I_sq

/-- Squared Hamiltonian identity for Eqs. (A18)–(A19):
$H_\epsilon^2 = \left((\mathrm{Re}\,F)^2 + (\mathrm{Im}\,F)^2 + \epsilon^2 - r^2 +
2 i \epsilon r\right) I_2$. -/
theorem symmetryBreakingPerturbedHam_sq (d n : ℕ) (r ε kx ky : ℝ) :
    symmetryBreakingPerturbedHam d n r ε kx ky * symmetryBreakingPerturbedHam d n r ε kx ky =
      ((((multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re ^ 2 +
          (multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im ^ 2 +
          ε ^ 2 - r ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * ε * r : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [symmetryBreakingPerturbedHam_def, Matrix.pauliVec_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [complex_sq_symmetry_breaking]

/-- Characteristic polynomial of $H_\epsilon(k_x, k_y)$. -/
theorem charpoly_symmetryBreakingPerturbedHam (d n : ℕ) (r ε kx ky : ℝ) :
    (symmetryBreakingPerturbedHam d n r ε kx ky).charpoly =
      Polynomial.X ^ 2 - Polynomial.C
        ((((multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re ^ 2 +
            (multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im ^ 2 +
            ε ^ 2 - r ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * ε * r : ℝ) : ℂ)) := by
  rw [symmetryBreakingPerturbedHam_def, Matrix.charpoly_pauliVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [complex_sq_symmetry_breaking]

/-- Eqs. (A18)–(A19): $H_\epsilon^2 = 0$ if and only if
$(\mathrm{Re}\,F)^2 + (\mathrm{Im}\,F)^2 + \epsilon^2 = r^2$ and $2 \epsilon r = 0$. -/
theorem symmetryBreakingPerturbedHam_sq_eq_zero_iff (d n : ℕ) (r ε kx ky : ℝ) :
    symmetryBreakingPerturbedHam d n r ε kx ky * symmetryBreakingPerturbedHam d n r ε kx ky = 0 ↔
      (multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re ^ 2 +
        (multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im ^ 2 + ε ^ 2 = r ^ 2 ∧
      2 * ε * r = 0 := by
  rw [symmetryBreakingPerturbedHam_def, Matrix.pauliVec_sq_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [complex_sq_symmetry_breaking]
  constructor
  · intro h
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, Complex.ofReal_im, Complex.zero_re, Complex.add_im,
      Complex.mul_im, Complex.zero_im] at hre him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re]
      linarith
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, add_zero, Complex.zero_im, h2]

private theorem separable_X_sq_sub_C_iff (w : ℂ) :
    (Polynomial.X ^ 2 - Polynomial.C w).Separable ↔ w ≠ 0 := by
  constructor
  · intro hsep hw
    rw [hw, map_zero, sub_zero] at hsep
    obtain ⟨a, b, hab⟩ := hsep
    have hev := congr_arg (Polynomial.eval 0) hab
    have hderiv : Polynomial.derivative (Polynomial.X ^ 2 : ℂ[X]) = 2 * Polynomial.X := by
      rw [Polynomial.derivative_X_pow]; simp [map_ofNat]
    rw [hderiv] at hev
    simp at hev
  · intro hw
    rw [Polynomial.Separable]
    have hderiv : Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C w) = 2 * Polynomial.X := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
      simp [map_ofNat]
    rw [hderiv]
    refine ⟨-Polynomial.C w⁻¹, Polynomial.C (2 * w)⁻¹ * Polynomial.X, ?_⟩
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hmul :
        -Polynomial.C w⁻¹ * (Polynomial.X ^ 2 - Polynomial.C w) +
          Polynomial.C (2 * w)⁻¹ * Polynomial.X * (2 * Polynomial.X) =
          Polynomial.C (w⁻¹ * w) + Polynomial.C ((2 * w)⁻¹ * 2 - w⁻¹) * Polynomial.X ^ 2 := by
      simp only [map_sub, map_mul, map_ofNat]; ring
    rw [hmul, inv_mul_cancel₀ hw]
    have hcoeff : (2 * w)⁻¹ * 2 - w⁻¹ = 0 := by field_simp [hw, h2]; ring
    rw [hcoeff, map_zero, zero_mul, add_zero, map_one]

/-- The characteristic polynomial of $H_\epsilon$ is separable if and only if Eqs. (A18)–(A19) do
not both hold. -/
theorem symmetryBreakingPerturbedHam_charpoly_separable_iff (d n : ℕ) (r ε kx ky : ℝ) :
    (symmetryBreakingPerturbedHam d n r ε kx ky).charpoly.Separable ↔
      ¬ ((multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re ^ 2 +
          (multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im ^ 2 + ε ^ 2 = r ^ 2 ∧
        2 * ε * r = 0) := by
  rw [charpoly_symmetryBreakingPerturbedHam, separable_X_sq_sub_C_iff,
    ← symmetryBreakingPerturbedHam_sq_eq_zero_iff, symmetryBreakingPerturbedHam_def,
    Matrix.pauliVec_sq_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [complex_sq_symmetry_breaking]

/-- **Complete EP Gapping Theorem** (Appendix A.2, lines 534–535): whenever $r \ne 0$ and
$\epsilon \ne 0$, for every $(k_x, k_y) \in \mathbb{R}^2$, $H_\epsilon(k_x, k_y)$ satisfies
$H_\epsilon^2 \ne 0$, has a separable characteristic polynomial, and splits over two distinct
eigenvalues $\mu_1 \ne \mu_2$. -/
theorem symmetryBreakingPerturbedHam_ep_gapped (d n : ℕ) {r ε : ℝ} (hr : r ≠ 0) (hε : ε ≠ 0)
    (kx ky : ℝ) :
    symmetryBreakingPerturbedHam d n r ε kx ky *
        symmetryBreakingPerturbedHam d n r ε kx ky ≠ 0 ∧
      (symmetryBreakingPerturbedHam d n r ε kx ky).charpoly.Separable ∧
      ∃ μ₁ μ₂ : ℂ, μ₁ ≠ μ₂ ∧
        (symmetryBreakingPerturbedHam d n r ε kx ky).charpoly =
          (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
  have h2er : 2 * ε * r ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hε) hr
  have hnsq : symmetryBreakingPerturbedHam d n r ε kx ky *
      symmetryBreakingPerturbedHam d n r ε kx ky ≠ 0 := by
    rw [ne_eq, symmetryBreakingPerturbedHam_sq_eq_zero_iff]; exact fun h ↦ h2er h.2
  have hsep : (symmetryBreakingPerturbedHam d n r ε kx ky).charpoly.Separable := by
    rw [symmetryBreakingPerturbedHam_charpoly_separable_iff]; exact fun h ↦ h2er h.2
  rw [charpoly_symmetryBreakingPerturbedHam] at hsep ⊢
  set w : ℂ :=
    (((multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).re ^ 2 +
        (multibrotIter d n ((kx : ℂ) + (ky : ℂ) * Complex.I)).im ^ 2 +
        ε ^ 2 - r ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * ε * r : ℝ) : ℂ)
  have hw0 : w ≠ 0 := (separable_X_sq_sub_C_iff w).mp hsep
  have hdeg : 0 < (Polynomial.X ^ 2 - Polynomial.C w).degree := by
    have hnat : (Polynomial.X ^ 2 - Polynomial.C w).natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    rw [Polynomial.natDegree_pos_iff_degree_pos.symm, hnat]; norm_num
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hz
  have hz0 : z ≠ 0 := fun h0 ↦ hw0 (by rw [← hz, h0]; norm_num)
  have hne : z ≠ -z := fun heq ↦ hz0 (by linear_combination heq / 2)
  refine ⟨hnsq, hsep, z, -z, hne, ?_⟩
  rw [← hz, map_pow, map_neg]; ring

/-- Whenever $r \ne 0$ and $\epsilon \ne 0$, the EP locus of $H_\epsilon$ in $\mathbb{R}^2$ is
empty (`∅`). -/
theorem symmetryBreakingPerturbedHam_epLocus_eq_empty (d n : ℕ) {r ε : ℝ} (hr : r ≠ 0)
    (hε : ε ≠ 0) :
    {p : ℝ × ℝ |
      symmetryBreakingPerturbedHam d n r ε p.1 p.2 *
        symmetryBreakingPerturbedHam d n r ε p.1 p.2 = 0} = ∅ ∧
    {p : ℝ × ℝ | ¬ (symmetryBreakingPerturbedHam d n r ε p.1 p.2).charpoly.Separable} = ∅ := by
  constructor <;> ext p
  · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact (symmetryBreakingPerturbedHam_ep_gapped d n hr hε p.1 p.2).1
  · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact (symmetryBreakingPerturbedHam_ep_gapped d n hr hε p.1 p.2).2.1

/-! ### Periodic Lattice Models Hosting Exceptional Multibrot Contours (Appendix B, Eqs. B1–B3) -/

/-- Periodic 2D $\mathcal{PT}$-symmetric lattice Hamiltonian (Appendix B, Eqs. (B1)–(B3)):
$d_{R,x}^p = \mathrm{Re}[F_n(\sin k_x + i \sin k_y, d)]$,
$d_{R,z}^p = \mathrm{Im}[F_n(\sin k_x + i \sin k_y, d)]$, and
$d_{I,y}^p = \cos k_x + \cos k_y$. -/
noncomputable def periodicPTFractalHam2D (d n : ℕ) (kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.pauliVec
    ![((multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).re : ℂ),
      Complex.I * ((Real.cos kx + Real.cos ky : ℝ) : ℂ),
      ((multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).im : ℂ)]

/-- Definitional unfolding of `periodicPTFractalHam2D`. -/
theorem periodicPTFractalHam2D_def (d n : ℕ) (kx ky : ℝ) :
    periodicPTFractalHam2D d n kx ky =
      Matrix.pauliVec
        ![((multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).re : ℂ),
          Complex.I * ((Real.cos kx + Real.cos ky : ℝ) : ℂ),
          ((multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).im : ℂ)] := by
  rw [periodicPTFractalHam2D.eq_1]

/-- Eqs. (B1)–(B3) written as a linear combination of $\sigma^x$, $\sigma^z$, and
$i (\cos k_x + \cos k_y) \sigma^y$. -/
theorem periodicPTFractalHam2D_eq_add (d n : ℕ) (kx ky : ℝ) :
    periodicPTFractalHam2D d n kx ky =
      ((multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).re : ℂ) •
          Matrix.pauliXFin ℂ +
        ((multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).im : ℂ) •
          Matrix.pauliZFin ℂ +
        (Complex.I * ((Real.cos kx + Real.cos ky : ℝ) : ℂ)) • Matrix.pauliYFin := by
  rw [periodicPTFractalHam2D_def, Matrix.pauliVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  abel

/-- $2\pi$-periodicity of `periodicPTFractalHam2D` in $k_x$. -/
theorem periodicPTFractalHam2D_add_two_pi_left (d n : ℕ) (kx ky : ℝ) :
    periodicPTFractalHam2D d n (kx + 2 * Real.pi) ky = periodicPTFractalHam2D d n kx ky := by
  simp only [periodicPTFractalHam2D_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- $2\pi$-periodicity of `periodicPTFractalHam2D` in $k_y$. -/
theorem periodicPTFractalHam2D_add_two_pi_right (d n : ℕ) (kx ky : ℝ) :
    periodicPTFractalHam2D d n kx (ky + 2 * Real.pi) = periodicPTFractalHam2D d n kx ky := by
  simp only [periodicPTFractalHam2D_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- `Function.Periodic` formulation in $k_x$ with period $2\pi$. -/
theorem periodicPTFractalHam2D_periodic_kx (d n : ℕ) (ky : ℝ) :
    Function.Periodic (fun kx ↦ periodicPTFractalHam2D d n kx ky) (2 * Real.pi) :=
  fun kx ↦ periodicPTFractalHam2D_add_two_pi_left d n kx ky

/-- `Function.Periodic` formulation in $k_y$ with period $2\pi$. -/
theorem periodicPTFractalHam2D_periodic_ky (d n : ℕ) (kx : ℝ) :
    Function.Periodic (fun ky ↦ periodicPTFractalHam2D d n kx ky) (2 * Real.pi) :=
  fun ky ↦ periodicPTFractalHam2D_add_two_pi_right d n kx ky

/-- `periodicPTFractalHam2D` is $\mathcal{PT}$-symmetric (`M.map star = M`). -/
theorem map_star_periodicPTFractalHam2D (d n : ℕ) (kx ky : ℝ) :
    (periodicPTFractalHam2D d n kx ky).map star = periodicPTFractalHam2D d n kx ky := by
  rw [periodicPTFractalHam2D_def, ptSymmPauliVec_iff]; simp

/-- Real-valued squared energy
$E^2(k_x, k_y) = |F_n(\sin k_x + i \sin k_y, d)|^2 - (\cos k_x + \cos k_y)^2$
of the periodic $\mathcal{PT}$-symmetric model. -/
noncomputable def periodicPTFractalSqEnergy (d n : ℕ) (kx ky : ℝ) : ℝ :=
  ‖multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)‖ ^ 2 -
    (Real.cos kx + Real.cos ky) ^ 2

/-- Component form $E^2(k_x, k_y) = \mathrm{Re}[F_n]^2 + \mathrm{Im}[F_n]^2 -
(\cos k_x + \cos k_y)^2$. -/
theorem periodicPTFractalSqEnergy_eq_re_sq_add_im_sq (d n : ℕ) (kx ky : ℝ) :
    periodicPTFractalSqEnergy d n kx ky =
      (multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).re ^ 2 +
        (multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).im ^ 2 -
        (Real.cos kx + Real.cos ky) ^ 2 := by
  rw [periodicPTFractalSqEnergy.eq_1, Complex.sq_norm, Complex.normSq_apply]; ring

/-- Clifford square identity $H_p(k_x, k_y)^2 = E^2(k_x, k_y) I_2$ for `periodicPTFractalHam2D`. -/
theorem periodicPTFractalHam2D_sq (d n : ℕ) (kx ky : ℝ) :
    periodicPTFractalHam2D d n kx ky * periodicPTFractalHam2D d n kx ky =
      (periodicPTFractalSqEnergy d n kx ky : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [periodicPTFractalHam2D_def, Matrix.pauliVec_sq,
    periodicPTFractalSqEnergy_eq_re_sq_add_im_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [pauli_sq_scalar_real]

/-- Characteristic polynomial of `periodicPTFractalHam2D`. -/
theorem charpoly_periodicPTFractalHam2D (d n : ℕ) (kx ky : ℝ) :
    (periodicPTFractalHam2D d n kx ky).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (periodicPTFractalSqEnergy d n kx ky : ℂ) := by
  rw [periodicPTFractalHam2D_def, Matrix.charpoly_pauliVec,
    periodicPTFractalSqEnergy_eq_re_sq_add_im_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [pauli_sq_scalar_real]

/-- Exact defective EP2 characterization for `periodicPTFractalHam2D`:
$H_p^2 = 0 \wedge H_p \ne 0 \iff |F_n(\sin k_x + i \sin k_y, d)|^2 = (\cos k_x + \cos k_y)^2
\wedge \cos k_x + \cos k_y \ne 0$. -/
theorem periodicPTFractalHam2D_ep2_iff (d n : ℕ) (kx ky : ℝ) :
    (periodicPTFractalHam2D d n kx ky * periodicPTFractalHam2D d n kx ky = 0 ∧
      periodicPTFractalHam2D d n kx ky ≠ 0) ↔
      ‖multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)‖ ^ 2 =
          (Real.cos kx + Real.cos ky) ^ 2 ∧
        Real.cos kx + Real.cos ky ≠ 0 := by
  rw [periodicPTFractalHam2D_def, Matrix.pauliVec_sq_eq_zero_iff, ne_eq,
    Matrix.pauliVec_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [pauli_sq_scalar_real]
  have hnorm :
      ‖multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)‖ ^ 2 =
        (multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).re ^ 2 +
          (multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm]
  constructor
  · rintro ⟨hsq, hne⟩
    have hE := Complex.ofReal_eq_zero.mp hsq
    refine ⟨by linarith, fun hcos ↦ hne ?_⟩
    have hsum :
        (multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).re ^ 2 +
          (multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).im ^ 2 = 0 := by
      rw [hcos] at hE; linarith
    have hre : (multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).re = 0 := by
      nlinarith
    have him : (multibrotIter d n ((Real.sin kx : ℂ) + (Real.sin ky : ℂ) * Complex.I)).im = 0 := by
      nlinarith
    simp only [hre, him, hcos, Complex.ofReal_zero, mul_zero, and_self]
  · rintro ⟨hEq, hcos⟩
    refine ⟨Complex.ofReal_eq_zero.mpr (by linarith), fun ⟨_, hmid, _⟩ ↦ hcos ?_⟩
    have hmid' := congr_arg Complex.im hmid
    rw [Complex.zero_im] at hmid'
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at hmid'
    exact hmid'

/-- At $(0, 0)$, for $d \ge 1$, the periodic model lies strictly inside the Fermi surface
($E^2 = -4 < 0$). -/
theorem periodicPTFractalSqEnergy_zero_zero {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    periodicPTFractalSqEnergy d n 0 0 = -4 := by
  simp [periodicPTFractalSqEnergy.eq_1, multibrotIter_zero hd]; norm_num

/-- At $(\pi, \pi)$, for $d \ge 1$, $E^2(\pi, \pi) = -4 < 0$. -/
theorem periodicPTFractalSqEnergy_pi_pi {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    periodicPTFractalSqEnergy d n Real.pi Real.pi = -4 := by
  simp [periodicPTFractalSqEnergy.eq_1, multibrotIter_zero hd]; norm_num

/-- At $(0, \pi)$, for $d \ge 1$, `periodicPTFractalHam2D d n 0 Real.pi = 0` (a nondefective
zero-matrix degeneracy, visible as pinch points in Fig. 8). -/
theorem periodicPTFractalHam2D_zero_pi {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    periodicPTFractalHam2D d n 0 Real.pi = 0 := by
  simp only [periodicPTFractalHam2D_def, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi,
    add_neg_cancel, Complex.ofReal_zero, zero_mul, add_zero, multibrotIter_zero hd, Complex.zero_re,
    Complex.zero_im, mul_zero, Matrix.pauliVec_eq_zero_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, and_self]

private theorem norm_multibrotIter_one_add_I_sq_ge_two :
    ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n → 2 ≤ ‖multibrotIter d n (1 + Complex.I)‖ ^ 2 := by
  intro d n hd hn
  let c0 : ℂ := 1 + Complex.I
  have hc0_sq : ‖c0‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [c0]; norm_num
  have hc0_ge1 : 1 ≤ ‖c0‖ := by nlinarith [norm_nonneg c0]
  have hc0_lt2 : ‖c0‖ < 2 := by nlinarith [norm_nonneg c0]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hone : ∀ m : ℕ, multibrotIter 1 m c0 = (m : ℂ) * c0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [multibrotIter_succ_step, pow_one, ih]; push_cast; ring
    rw [hone n, norm_mul, mul_pow, hc0_sq, Complex.norm_natCast]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [multibrotIter_one_step hd, hc0_sq]
    · have hge2 : ∀ m : ℕ, 2 ≤ m → 2 ≤ ‖multibrotIter d m c0‖ := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le hm with hEq | hGt
          · have hm1 : m = 1 := by omega
            subst hm1
            rw [multibrotIter_two_step hd]
            by_cases hd_case : d = 2
            · subst hd_case
              have hval : c0 ^ 2 + c0 = 1 + 3 * Complex.I := by
                dsimp [c0]; ring_nf; simp [Complex.I_sq]; ring
              have hsq10 : ‖c0 ^ 2 + c0‖ ^ 2 = 10 := by
                rw [hval, Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
              nlinarith [norm_nonneg (c0 ^ 2 + c0)]
            · by_cases hd3 : d = 3
              · subst hd3
                have hval : c0 ^ 3 + c0 = -1 + 3 * Complex.I := by
                  dsimp [c0]; ring_nf; simp [Complex.I_sq]; ring
                have hsq10 : ‖c0 ^ 3 + c0‖ ^ 2 = 10 := by
                  rw [hval, Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
                nlinarith [norm_nonneg (c0 ^ 3 + c0)]
              · have hd4 : 4 ≤ d := by omega
                have hc0_pow4 : ‖c0‖ ^ 4 = (‖c0‖ ^ 2) ^ 2 := by ring
                have hpow4 : (4 : ℝ) ≤ ‖c0‖ ^ 4 := by rw [hc0_pow4, hc0_sq]; norm_num
                have hpowd : 4 ≤ ‖c0 ^ d‖ := by
                  rw [norm_pow]; exact le_trans hpow4 (pow_le_pow_right₀ hc0_ge1 hd4)
                have htri : ‖c0 ^ d‖ ≤ ‖c0 ^ d + c0‖ + ‖c0‖ := by
                  simpa using norm_sub_le (c0 ^ d + c0) c0
                linarith
          · have ihm := ih (by omega)
            rw [multibrotIter_succ_step]
            set z := multibrotIter d m c0
            have hpow2 : 4 ≤ ‖z‖ ^ 2 := by nlinarith
            have hpowd : 4 ≤ ‖z ^ d‖ := by
              rw [norm_pow]; exact le_trans hpow2 (pow_le_pow_right₀ (by linarith) hd2)
            have htri : ‖z ^ d‖ ≤ ‖z ^ d + c0‖ + ‖c0‖ := by
              simpa using norm_sub_le (z ^ d + c0) c0
            linarith
      have h2 := hge2 n hn2
      nlinarith

/-- At $(\pi/2, \pi/2)$, for all $d \ge 1$ and $n \ge 1$, $\cos(\pi/2) + \cos(\pi/2) = 0$ and
$E^2(\pi/2, \pi/2) \ge 2 > 0$ (strictly in the $\mathcal{PT}$-symmetric phase). -/
theorem periodicPTFractalSqEnergy_pi_div_two {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    2 ≤ periodicPTFractalSqEnergy d n (Real.pi / 2) (Real.pi / 2) ∧
      0 < periodicPTFractalSqEnergy d n (Real.pi / 2) (Real.pi / 2) := by
  have hge := norm_multibrotIter_one_add_I_sq_ge_two hd hn
  have hval : periodicPTFractalSqEnergy d n (Real.pi / 2) (Real.pi / 2) =
      ‖multibrotIter d n (1 + Complex.I)‖ ^ 2 := by
    simp [periodicPTFractalSqEnergy.eq_1]
  rw [hval]
  exact ⟨hge, by linarith⟩

/-- Non-emptiness of the periodic Fermi surface and authentic defective EP2 contour for all
$d \ge 1$ and $n \ge 1$: along $t \mapsto (t, t)$ on $t \in (0, \pi/2)$, there exists $t$ where
`periodicPTFractalHam2D d n t t` is a genuine defective, non-diagonalizable EP2. -/
theorem exists_periodicPTFractalEP2_diagonal {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ t ∈ Set.Ioo 0 (Real.pi / 2),
      periodicPTFractalSqEnergy d n t t = 0 ∧
      Real.cos t + Real.cos t ≠ 0 ∧
      periodicPTFractalHam2D d n t t * periodicPTFractalHam2D d n t t = 0 ∧
      periodicPTFractalHam2D d n t t ≠ 0 ∧
      ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (D : Fin 2 → ℂ),
        periodicPTFractalHam2D d n t t = P.val * Matrix.diagonal D * P.inv := by
  let g : ℝ → ℝ := fun t ↦ periodicPTFractalSqEnergy d n t t
  have hc_path : Continuous fun t : ℝ ↦
      multibrotIter d n ((Real.sin t : ℂ) + (Real.sin t : ℂ) * Complex.I) :=
    (continuous_multibrotIter d n).comp
      ((Complex.continuous_ofReal.comp Real.continuous_sin).add
        ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const))
  have hg_cont : Continuous g := by
    change Continuous fun t ↦ ‖multibrotIter d n ((Real.sin t : ℂ) +
      (Real.sin t : ℂ) * Complex.I)‖ ^ 2 - (Real.cos t + Real.cos t) ^ 2
    exact ((hc_path.norm.pow 2).sub ((Real.continuous_cos.add Real.continuous_cos).pow 2))
  have hpi2 : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hg0 : g 0 < 0 := by
    change periodicPTFractalSqEnergy d n 0 0 < 0
    rw [periodicPTFractalSqEnergy_zero_zero hd n]; norm_num
  have hg1 : 0 < g (Real.pi / 2) := (periodicPTFractalSqEnergy_pi_div_two hd hn).2
  obtain ⟨t, ht_mem, ht0⟩ :=
    intermediate_value_Ioo hpi2.le hg_cont.continuousOn (Set.mem_Ioo.mpr ⟨hg0, hg1⟩)
  have ht_cos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_mem.1, Real.pi_pos], ht_mem.2⟩
  have hcos_ne : Real.cos t + Real.cos t ≠ 0 := by linarith
  have hep : periodicPTFractalHam2D d n t t * periodicPTFractalHam2D d n t t = 0 ∧
      periodicPTFractalHam2D d n t t ≠ 0 := by
    rw [periodicPTFractalHam2D_ep2_iff]
    refine ⟨?_, hcos_ne⟩
    have h : periodicPTFractalSqEnergy d n t t = 0 := ht0
    rw [periodicPTFractalSqEnergy.eq_1] at h; linarith
  exact ⟨t, ht_mem, ht0, hcos_ne, hep.1, hep.2,
    not_diagonalizable_of_sq_eq_zero_of_ne_zero hep.1 hep.2⟩

end Papers.arxiv_2304_09188
