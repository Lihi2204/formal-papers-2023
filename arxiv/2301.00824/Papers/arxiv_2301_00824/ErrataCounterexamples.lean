module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Parhizkar, Victor Galitski, "A
   Generic Topological Criterion for Flat Bands in Two Dimensions", arXiv:2301.00824 (v2),
   https://arxiv.org/abs/2301.00824, DOI: https://doi.org/10.1103/PhysRevB.110.L121111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00824.DiracAlgebra
public import Papers.arxiv_2301_00824.MoireGaugeFields
public import Papers.arxiv_2301_00824.TopologicalFlatBand
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples and Exact Repairs for Source Discrepancies

Formalizes genuine-carrier counterexamples and exact mathematical repairs for five statement
discrepancies in `main.tex` (`arXiv:2301.00824v2`), together with verification of a `v1` typo
already fixed in `v2`:

1. **Sign of the $O(H)$ splitting term in $L_1^-$ (Eq. (20), line 316)**: For $s = -1$ and small
   $H > 0$, $L_1^-(H) = -L_0 - \frac{4\pi^2}{27}\frac{\nu^3}{u^3} H + O(H^2)$ carries a minus
   sign on the $O(H)$ term, refuting $+ \frac{4\pi^2}{27}\frac{\nu^3}{u^3} H$.
2. **Antisymmetrization of the non-Abelian field-strength cross-term (line 197)**: Under
   $[D_\mu, D_\nu] = i F_{\mu\nu}$, the commutator $[D_1, D_2]$ carries
   $-2i\gamma_5\gamma_3 (\mathcal{A}_1 \mathcal{S}_2 - \mathcal{A}_2 \mathcal{S}_1)$, whereas
   line 197 writes $+2i\gamma_5\gamma_3 \mathcal{A}_\mu \mathcal{S}_\nu$ without antisymmetry.
3. **Magic twist-angle inversion formula (`arXiv:2301.00824v1`; fixed in `v2` `main.tex`,
   line 312)**: Inverting $L = a / (2\sin(\theta/2))$ yields $\theta = 2\arcsin(a / (2L))$
   (matching `v2` `main.tex`), whereas the superseded `v1` expression $\theta = 2\arcsin(L/2)$
   fails whenever $L^2 \neq a$ (and falls outside $[-1, 1]$ for $L > 2$).
4. **Coordinate orientation for boundary orthogonality of $\mathcal{S}_a$ (lines 149, 256, 281,
   299)**: Under the Fig. 1(b) orientation $\mathbf{q}_1^\theta = q^\theta(0, -1)$, $\mathcal{S}_a$
   is perpendicular to $\partial\triangledown$; rotating $\mathbf{q}_1^\theta$ to
   $q^\theta(-1, 0)$ (line 281) without rotating the phases $e^{i(j-1)2\pi/3}$ in $U(\mathbf{r})$
   makes $\mathcal{S}_a$ tangential rather than perpendicular to the boundary edge.
5. **Chiral spin-coupling cross-term in $(2+0)$D (Eq. (10), lines 244–245)**: In the 4-component
   chiral basis, $\bar{\psi}_\mp \gamma^a \psi_\pm = 0$ identically, whereas the true spin-chiral
   coupling is $s\,\bar{\psi}_\mp (\mathcal{S}_1 \gamma^0\gamma^2 - \mathcal{S}_2 \gamma^0\gamma^1)
   \psi_\pm$.
6. **Non-vanishing of $\mathcal{S}_a$ on the hexagonal bisector locus (Fig. 2(c), line 209)**:
   Along the green dashed hexagon ($\mathbf{q}_1^\theta \cdot \mathbf{r} = 2\pi/3$),
   $\mathcal{S}_a$ does not vanish identically; it vanishes on the nodal vertex/midpoint lattice.

All proofs use standard Lean axioms; see `README.md#formalization-notes` for the accompanying
prose summary.

## Source correspondence

- `main.tex` (`arXiv:2301.00824v2`), lines 149, 197, 209, 244–245, 256, 281, 287, 299, 312, 316
  (with item 3 also referencing the superseded `v1` expression).
-/

public section

namespace Papers.arxiv_2301_00824

open Complex Real Matrix

/-! ### Erratum 1: Sign of the $O(H)$ Splitting Term in $L_1^-$ (Eq. (20), line 316) -/

/-- For all $u > 0$, $\nu > 0$, and subcritical $0 < H < \frac{3\sqrt{3}}{4\pi}\frac{u^2}{\nu^2}$,
the minus branch satisfies $L_1^-(H) < -L_0$, refuting a $+ \frac{4\pi^2}{27}\frac{\nu^3}{u^3}H$
linear term. -/
theorem erratum1_magicLengthH1_minus_lt {u ν H : ℝ}
    (hu : 0 < u) (hν : 0 < ν) (hH₀ : 0 < H)
    (hH_crit : H < (3 * Real.sqrt 3 / (4 * Real.pi)) * (u ^ 2 / ν ^ 2)) :
    magicLengthH1 (-1) u ν H < -firstMagicLength u ν := by
  let A : ℝ := 2 * u / (ν * H)
  let B : ℝ := 16 * Real.pi / (3 * Real.sqrt 3 * H)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB_lt_A2 : B < A ^ 2 := by
    dsimp [A, B]
    have hmul := mul_lt_mul_of_pos_right hH_crit (show 0 < 4 * Real.pi * ν ^ 2 by positivity)
    have hH_ne : H ≠ 0 := hH₀.ne'
    have hν_ne : ν ≠ 0 := hν.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hpi_ne, hν_ne] at hmul
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (2 * u / (ν * H)) ^ 2 * (3 * Real.sqrt 3 * H) =
        12 * Real.sqrt 3 * u ^ 2 / (ν ^ 2 * H) := by
      field_simp [hH_ne, hν_ne]
      ring
    rw [h1, lt_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg u, sq_nonneg ν]
  have hAB_pos : 0 < A ^ 2 - B := by linarith
  let R : ℝ := Real.sqrt (A ^ 2 - B)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = A ^ 2 - B := Real.sq_sqrt hAB_pos.le
  have hR_lt_A : R < A := by nlinarith
  have hAR_pos : 0 < A + R := by linarith
  have hAR_lt_2A : A + R < 2 * A := by linarith
  have hAB : (2 * u / (ν * H)) ^ 2 + -1 * (16 * Real.pi / (3 * Real.sqrt 3 * H)) = A ^ 2 - B := by
    dsimp [A, B]; ring
  have h_rat : magicLengthH1 (-1) u ν H = -B / (A + R) := by
    rw [magicLengthH1_def, hAB]
    change -A + R = -B / (A + R)
    rw [eq_div_iff hAR_pos.ne']
    nlinarith [hR_sq]
  have h_L0 : firstMagicLength u ν = B / (2 * A) := by
    dsimp [A, B]
    rw [firstMagicLength_def]
    have hH_ne : H ≠ 0 := hH₀.ne'
    have hν_ne : ν ≠ 0 := hν.ne'
    have hu_ne : u ≠ 0 := hu.ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hH_ne, hν_ne, hu_ne, h3_ne]
    ring
  rw [h_rat, h_L0, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hB_pos hAR_pos hAR_lt_2A

/-- Concrete counterexample refuting $L_1^-(H) = -L_0 + \frac{4\pi^2}{27}\frac{\nu^3}{u^3} H$
at $u = 1$, $\nu = 1$, $H = 1/10$. -/
theorem erratum1_counterexample_witness :
    ∃ u ν H : ℝ, 0 < u ∧ 0 < ν ∧ 0 < H ∧
      H < (3 * Real.sqrt 3 / (4 * Real.pi)) * (u ^ 2 / ν ^ 2) ∧
      magicLengthH1 (-1) u ν H ≠
        -firstMagicLength u ν + (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H := by
  have hsub : (1 / 10 : ℝ) < (3 * Real.sqrt 3 / (4 * Real.pi)) * (1 ^ 2 / 1 ^ 2) := by
    have h3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < 4 * Real.pi := by positivity
    rw [one_pow, div_one, mul_one, lt_div_iff₀ hpi_pos]
    linarith
  refine ⟨1, 1, 1 / 10, zero_lt_one, zero_lt_one, by norm_num, hsub, ?_⟩
  have hlt := erratum1_magicLengthH1_minus_lt (u := 1) (ν := 1) (H := 1 / 10)
    zero_lt_one zero_lt_one (by norm_num) hsub
  have hpos : (0 : ℝ) < (4 * Real.pi ^ 2 / 27) * (1 ^ 3 / 1 ^ 3) * (1 / 10) := by positivity
  linarith

/-- Exact asymptotic repair: $L_1^-(H) = -L_0 - \frac{4\pi^2}{27}\frac{\nu^3}{u^3}H + O(H^2)$. -/
theorem erratum1_repair_asymptotic {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    ∃ C > 0, ∀ H : ℝ, 0 < H → H ≤ (3 * Real.sqrt 3 / (8 * Real.pi)) * (u ^ 2 / ν ^ 2) →
      |magicLengthH1 (-1) u ν H -
          (-firstMagicLength u ν - (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H)| ≤
        C * H ^ 2 := by
  simpa using magicLengthH1_asymptotic hu hν (Or.inr rfl)

/-! ### Erratum 2: Antisymmetrization of the Non-Abelian Field-Strength Cross-Term (line 197) -/

/-- First spatial covariant connection matrix
$M_1(\mathbf{r}) = i\mathcal{A}_1(\mathbf{r})\gamma_5 +
i\mathcal{S}_1(\mathbf{r})(i\gamma_3)$. -/
noncomputable def nonAbelianConn1 (u ν K_D ω θ : ℝ) (r : Plane) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I * (gaugeA1 u ν K_D ω θ r : ℂ)) • gamma5 +
    (Complex.I * (gaugeS1 u ν K_D ω θ r : ℂ)) • (Complex.I • gamma3)

theorem nonAbelianConn1_def (u ν K_D ω θ : ℝ) (r : Plane) :
    nonAbelianConn1 u ν K_D ω θ r =
      (Complex.I * (gaugeA1 u ν K_D ω θ r : ℂ)) • gamma5 +
        (Complex.I * (gaugeS1 u ν K_D ω θ r : ℂ)) • (Complex.I • gamma3) := by
  unfold nonAbelianConn1; rfl

/-- Second spatial covariant connection matrix
$M_2(\mathbf{r}) = i\mathcal{A}_2(\mathbf{r})\gamma_5 +
i\mathcal{S}_2(\mathbf{r})(i\gamma_3)$. -/
noncomputable def nonAbelianConn2 (u ν K_D ω θ : ℝ) (r : Plane) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I * (gaugeA2 u ν K_D ω θ r : ℂ)) • gamma5 +
    (Complex.I * (gaugeS2 u ν K_D ω θ r : ℂ)) • (Complex.I • gamma3)

theorem nonAbelianConn2_def (u ν K_D ω θ : ℝ) (r : Plane) :
    nonAbelianConn2 u ν K_D ω θ r =
      (Complex.I * (gaugeA2 u ν K_D ω θ r : ℂ)) • gamma5 +
        (Complex.I * (gaugeS2 u ν K_D ω θ r : ℂ)) • (Complex.I • gamma3) := by
  unfold nonAbelianConn2; rfl

/-- Un-antisymmetrized non-Abelian cross-term
$2i\gamma_5\gamma_3 \mathcal{A}_\mu \mathcal{S}_\nu$. -/
noncomputable def unantisymmetrizedCrossTerm (A_mu S_nu : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * Complex.I * ((A_mu * S_nu : ℝ) : ℂ)) • (gamma5 * gamma3)

theorem unantisymmetrizedCrossTerm_def (A_mu S_nu : ℝ) :
    unantisymmetrizedCrossTerm A_mu S_nu =
      (2 * Complex.I * ((A_mu * S_nu : ℝ) : ℂ)) • (gamma5 * gamma3) := by
  unfold unantisymmetrizedCrossTerm; rfl

/-- Exact antisymmetrized commutator cross-term
$-2i\gamma_5\gamma_3 (\mathcal{A}_\mu \mathcal{S}_\nu - \mathcal{A}_\nu \mathcal{S}_\mu)$. -/
noncomputable def antisymmetrizedCrossTerm (A_mu A_nu S_mu S_nu : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (-2 * Complex.I * (((A_mu * S_nu - A_nu * S_mu : ℝ)) : ℂ)) • (gamma5 * gamma3)

theorem antisymmetrizedCrossTerm_def (A_mu A_nu S_mu S_nu : ℝ) :
    antisymmetrizedCrossTerm A_mu A_nu S_mu S_nu =
      (-2 * Complex.I * (((A_mu * S_nu - A_nu * S_mu : ℝ)) : ℂ)) • (gamma5 * gamma3) := by
  unfold antisymmetrizedCrossTerm; rfl

/-- Exact commutator $[M_1, M_2] = M_1 M_2 - M_2 M_1$ of the spatial covariant connections,
yielding the antisymmetrized non-Abelian cross-term. -/
theorem commutator_nonAbelianConn_eq (u ν K_D ω θ : ℝ) (r : Plane) :
    nonAbelianConn1 u ν K_D ω θ r * nonAbelianConn2 u ν K_D ω θ r -
        nonAbelianConn2 u ν K_D ω θ r * nonAbelianConn1 u ν K_D ω θ r =
      antisymmetrizedCrossTerm (gaugeA1 u ν K_D ω θ r) (gaugeA2 u ν K_D ω θ r)
        (gaugeS1 u ν K_D ω θ r) (gaugeS2 u ν K_D ω θ r) := by
  rw [nonAbelianConn1_def, nonAbelianConn2_def, antisymmetrizedCrossTerm_def]
  have hanti : gamma3 * gamma5 = -(gamma5 * gamma3) :=
    eq_neg_of_add_eq_zero_left gamma3_mul_gamma5_add
  set a1 : ℂ := (gaugeA1 u ν K_D ω θ r : ℂ)
  set a2 : ℂ := (gaugeA2 u ν K_D ω θ r : ℂ)
  set s1 : ℂ := (gaugeS1 u ν K_D ω θ r : ℂ)
  set s2 : ℂ := (gaugeS2 u ν K_D ω θ r : ℂ)
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    gamma5_mul_gamma5, gamma3_mul_gamma3, hanti]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring_nf
  linear_combination
    (2 * Complex.I * (a1 * s2 - a2 * s1) * (gamma5 * gamma3) i j) * hI

/-- The repaired cross-term is strictly antisymmetric under $1 \leftrightarrow 2$. -/
theorem antisymmetrizedCrossTerm_antisymm (A1 A2 S1 S2 : ℝ) :
    antisymmetrizedCrossTerm A1 A2 S1 S2 = -antisymmetrizedCrossTerm A2 A1 S2 S1 := by
  rw [antisymmetrizedCrossTerm_def, antisymmetrizedCrossTerm_def]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma inner_plane_vals (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

private lemma exp_neg_I_mul_real (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma exp_I_mul_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  have h : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := by ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- Concrete moiré bilayer counterexample refuting antisymmetry of the un-antisymmetrized
cross-term $2i\gamma_5\gamma_3 \mathcal{A}_\mu \mathcal{S}_\nu$: at $u = \nu = K_D = 1$,
$\omega = 0$, $\theta = \pi/3$, and $\mathbf{r} = (\frac{\pi}{2\sqrt{3}}, \frac{\pi}{2})$,
$\mathcal{A}_1 \mathcal{S}_2 = \frac{\sqrt{3}}{4} \neq -\frac{3\sqrt{3}}{4} =
\mathcal{A}_2 \mathcal{S}_1$. -/
theorem erratum2_counterexample_witness :
    ∃ (u ν K_D ω θ : ℝ) (r : Plane),
      unantisymmetrizedCrossTerm (gaugeA1 u ν K_D ω θ r) (gaugeS2 u ν K_D ω θ r) ≠
        -unantisymmetrizedCrossTerm (gaugeA2 u ν K_D ω θ r) (gaugeS1 u ν K_D ω θ r) := by
  let r : Plane := mkPlane (Real.pi / (2 * Real.sqrt 3)) (Real.pi / 2)
  refine ⟨1, 1, 1, 0, Real.pi / 3, r, ?_⟩
  have hsin30 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
    have : Real.pi / 3 / 2 = Real.pi / 6 := by ring
    rw [this, Real.sin_pi_div_six]
  have hq1 : qVec1 1 0 (Real.pi / 3) = mkPlane 0 (-1) := by
    rw [qVec1_def, zero_div, Real.sinh_zero, hsin30]
    norm_num
  have hq2 : qVec2 1 0 (Real.pi / 3) = mkPlane (Real.sqrt 3 / 2) (1 / 2) := by
    rw [qVec2_def, hq1, rot120_def, mkPlane_apply_zero, mkPlane_apply_one]
    ext i
    match i with
    | 0 => simp [mkPlane_apply_zero]
    | 1 => simp [mkPlane_apply_one]
  have hq3 : qVec3 1 0 (Real.pi / 3) = mkPlane (-Real.sqrt 3 / 2) (1 / 2) := by
    rw [qVec3_def, hq2, rot120_def, mkPlane_apply_zero, mkPlane_apply_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i
    match i with
    | 0 => simp [mkPlane_apply_zero]; norm_num; ring
    | 1 => simp [mkPlane_apply_one]; linear_combination (1 / 4 : ℝ) * h3
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hip1 : inner ℝ (qVec1 1 0 (Real.pi / 3)) r = -(Real.pi / 2) := by
    rw [inner_plane_vals, hq1]; dsimp [r]; simp
  have hip2 : inner ℝ (qVec2 1 0 (Real.pi / 3)) r = Real.pi / 2 := by
    rw [inner_plane_vals, hq2]; dsimp [r]; simp
    field_simp [hsqrt3_ne]; ring
  have hip3 : inner ℝ (qVec3 1 0 (Real.pi / 3)) r = 0 := by
    rw [inner_plane_vals, hq3]; dsimp [r]; simp
    field_simp [hsqrt3_ne]; ring
  have hip1_neg : inner ℝ (qVec1 1 0 (Real.pi / 3)) (-r) = Real.pi / 2 := by
    rw [inner_neg_right, hip1]; ring
  have hip2_neg : inner ℝ (qVec2 1 0 (Real.pi / 3)) (-r) = -(Real.pi / 2) := by
    rw [inner_neg_right, hip2]
  have hip3_neg : inner ℝ (qVec3 1 0 (Real.pi / 3)) (-r) = 0 := by
    rw [inner_neg_right, hip3, neg_zero]
  have h4pi :
      (2 * Real.pi * ((2 : ℝ) : ℂ) / 3 : ℂ) = ((2 * Real.pi - 2 * Real.pi / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have h2pi : (2 * Real.pi * ((1 : ℝ) : ℂ) / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hU_pos : tunnelingU 1 0 (Real.pi / 3) r =
      ((Real.sqrt 3 - 1) / 2 : ℝ) + Complex.I * (((3 - Real.sqrt 3) / 2 : ℝ)) := by
    rw [tunnelingU_def, Fin.sum_univ_three]
    simp only [qVec_zero, qVec_one, qVec_two, hip1, hip2, hip3,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_zero, mul_zero, zero_div, mul_one, one_mul, Complex.exp_zero]
    rw [exp_neg_I_mul_real, exp_neg_I_mul_real,
      h2pi, h4pi, exp_I_mul_real, exp_I_mul_real]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      cos_two_pi_div_three_val, sin_two_pi_div_three_val]
    apply Complex.ext <;> simp <;> ring
  have hU_neg : tunnelingU 1 0 (Real.pi / 3) (-r) =
      ((-(Real.sqrt 3 + 1)) / 2 : ℝ) + Complex.I * (((-(3 + Real.sqrt 3)) / 2 : ℝ)) := by
    rw [tunnelingU_def, Fin.sum_univ_three]
    simp only [qVec_zero, qVec_one, qVec_two, hip1_neg, hip2_neg, hip3_neg,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_zero, mul_zero, zero_div, mul_one, one_mul, Complex.exp_zero]
    rw [exp_neg_I_mul_real, exp_neg_I_mul_real,
      h2pi, h4pi, exp_I_mul_real, exp_I_mul_real]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      cos_two_pi_div_three_val, sin_two_pi_div_three_val]
    apply Complex.ext <;> simp <;> ring
  have hA1 : gaugeA1 1 1 1 0 (Real.pi / 3) r = -1 / 2 := by
    rw [gaugeA1_def, hU_pos, hU_neg]; simp; ring
  have hA2 : gaugeA2 1 1 1 0 (Real.pi / 3) r = -Real.sqrt 3 / 2 := by
    rw [gaugeA2_def, hU_pos, hU_neg]; simp; ring
  have hS1 : gaugeS1 1 1 1 0 (Real.pi / 3) r = 3 / 2 := by
    rw [gaugeS1_def, hU_pos, hU_neg]; simp; ring
  have hS2 : gaugeS2 1 1 1 0 (Real.pi / 3) r = -Real.sqrt 3 / 2 := by
    rw [gaugeS2_def, hU_pos, hU_neg]; simp; ring
  rw [hA1, hA2, hS1, hS2, unantisymmetrizedCrossTerm_def, unantisymmetrizedCrossTerm_def]
  intro heq
  have h02 := congr_fun (congr_fun heq 0) 2
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at h02
  have hmat02 : (gamma5 * gamma3) 0 2 = -1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]; simp
  rw [hmat02] at h02
  have him := congr_arg Complex.im h02
  simp at him
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  exact h3 (by linarith)

/-! ### Erratum 3: Magic Twist-Angle Inversion Formula (`arXiv:2301.00824v1`; fixed in `v2`,
line 312) -/

/-- Counterexample refuting the superseded `arXiv:2301.00824v1` expression
$\theta = 2\arcsin(L/2)$ at the graphene lattice constant $a = 2.46\,\text{\AA}$ and
$\theta = \pi/3$: here $L = a / (2\sin(\theta/2)) = 2.46 > 2$, so $2\arcsin(L/2) = \pi \neq \pi/3$,
whereas the corrected `v2` formula (`main.tex`, line 312) gives $2\arcsin(a / (2L)) = \pi/3$. -/
theorem erratum3_counterexample_physical :
    ∃ a θ L : ℝ, 0 < a ∧ 0 < θ ∧ θ < Real.pi ∧
      L = a / (2 * Real.sin (θ / 2)) ∧
      2 * Real.arcsin (L / 2) ≠ θ ∧
      2 * Real.arcsin (a / (2 * L)) = θ := by
  refine ⟨246 / 100, Real.pi / 3, 246 / 100, by norm_num, by positivity,
    by linarith [Real.pi_pos], ?_, ?_, ?_⟩
  · have hsin : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
      have : Real.pi / 3 / 2 = Real.pi / 6 := by ring
      rw [this, Real.sin_pi_div_six]
    rw [hsin]
    norm_num
  · have hge : (1 : ℝ) ≤ (246 / 100) / 2 := by norm_num
    rw [Real.arcsin_of_one_le hge]
    linarith [Real.pi_pos]
  · have harg : (246 / 100 : ℝ) / (2 * (246 / 100 : ℝ)) = Real.sin (Real.pi / 6) := by
      rw [Real.sin_pi_div_six]
      norm_num
    rw [harg, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring

/-- Counterexample even inside the domain $L \le 2$ refuting the superseded `arXiv:2301.00824v1`
expression $\theta = 2\arcsin(L/2)$: for $a = 1$ and $\theta = 2\arcsin(1/4)$,
$L = a / (2\sin(\theta/2)) = 2$, so $2\arcsin(L/2) = \pi \neq \theta$. -/
theorem erratum3_counterexample_in_domain :
    ∃ a θ L : ℝ, 0 < a ∧ 0 < θ ∧ θ < Real.pi ∧ L ≤ 2 ∧
      L = a / (2 * Real.sin (θ / 2)) ∧
      2 * Real.arcsin (L / 2) ≠ θ ∧
      2 * Real.arcsin (a / (2 * L)) = θ := by
  let θ : ℝ := 2 * Real.arcsin (1 / 4)
  have hθ₀ : 0 < θ := by
    dsimp [θ]
    have : 0 < Real.arcsin (1 / 4) := Real.arcsin_pos.mpr (by norm_num)
    linarith
  have hθπ : θ < Real.pi := by
    dsimp [θ]
    have : Real.arcsin (1 / 4) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
    linarith
  refine ⟨1, θ, 2, zero_lt_one, hθ₀, hθπ, le_rfl, ?_, ?_, ?_⟩
  · have hhalf : θ / 2 = Real.arcsin (1 / 4) := by dsimp [θ]; ring
    rw [hhalf, Real.sin_arcsin (by norm_num) (by norm_num)]
    norm_num
  · have hge : (1 : ℝ) ≤ (2 : ℝ) / 2 := by norm_num
    rw [Real.arcsin_of_one_le hge]
    linarith
  · dsimp [θ]
    norm_num

/-- Exact twist-angle inversion equivalence matching `arXiv:2301.00824v2` (`main.tex`, line 312):
$L = a / (2\sin(\theta/2)) \iff \theta = 2\arcsin(a/(2L))$. -/
theorem erratum3_repair {a θ L : ℝ} (ha : 0 < a) (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    L = a / (2 * Real.sin (θ / 2)) ↔ θ = 2 * Real.arcsin (a / (2 * L)) :=
  twistAngle_eq_iff ha hθ₀ hθπ

/-! ### Erratum 4: Coordinate Orientation for Boundary Orthogonality (line 281) -/

/-- Spatial emergent spin gauge vector field $\mathcal{S}(\mathbf{r}) = (\mathcal{S}_1(\mathbf{r}),
\mathcal{S}_2(\mathbf{r}))$. -/
noncomputable def spinVec (u ν K_D ω θ : ℝ) (r : Plane) : Plane :=
  mkPlane (gaugeS1 u ν K_D ω θ r) (gaugeS2 u ν K_D ω θ r)

theorem spinVec_def (u ν K_D ω θ : ℝ) (r : Plane) :
    spinVec u ν K_D ω θ r = mkPlane (gaugeS1 u ν K_D ω θ r) (gaugeS2 u ν K_D ω θ r) := by
  unfold spinVec; rfl

/-- Under the standard orientation $\mathbf{q}_1^\theta = q^\theta(0, -1)$ used in `Defs.lean`,
the boundary edge $\mathbf{q}_1^\theta \cdot \mathbf{r} = 0$ is $y = 0$ with tangent vector
$\hat{x} = (1, 0)$, and $\mathcal{S}(\mathbf{r})$ is perpendicular to this edge
($\mathcal{S}_1 = 0$). -/
theorem spinVec_perp_edge1_fig1b (u ν K_D θ x : ℝ) :
    inner ℝ (qVec1 K_D 0 θ) (mkPlane x 0) = 0 ∧
      inner ℝ (spinVec u ν K_D 0 θ (mkPlane x 0)) (mkPlane 1 0) = 0 := by
  have hq1 : qVec1 K_D 0 θ = mkPlane 0 (-2 * K_D * Real.sin (θ / 2)) := by
    rw [qVec1_def, zero_div, Real.sinh_zero]
    norm_num
  have hq2 : qVec2 K_D 0 θ =
      mkPlane (Real.sqrt 3 * K_D * Real.sin (θ / 2)) (K_D * Real.sin (θ / 2)) := by
    rw [qVec2_def, hq1, rot120_def, mkPlane_apply_zero, mkPlane_apply_one]
    ext i
    match i with
    | 0 => simp [mkPlane_apply_zero]; ring
    | 1 => simp [mkPlane_apply_one]; ring
  have hq3 : qVec3 K_D 0 θ =
      mkPlane (-Real.sqrt 3 * K_D * Real.sin (θ / 2)) (K_D * Real.sin (θ / 2)) := by
    rw [qVec3_def, hq2, rot120_def, mkPlane_apply_zero, mkPlane_apply_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i
    match i with
    | 0 => simp [mkPlane_apply_zero]; ring
    | 1 => simp [mkPlane_apply_one]; ring_nf; rw [h3]; ring
  set φ : ℝ := Real.sqrt 3 * K_D * Real.sin (θ / 2) * x
  have hip1 : inner ℝ (qVec1 K_D 0 θ) (mkPlane x 0) = 0 := by
    rw [inner_plane_vals, hq1]; simp
  have hip2 : inner ℝ (qVec2 K_D 0 θ) (mkPlane x 0) = φ := by
    rw [inner_plane_vals, hq2]; simp [φ]
  have hip3 : inner ℝ (qVec3 K_D 0 θ) (mkPlane x 0) = -φ := by
    rw [inner_plane_vals, hq3]; simp [φ]
  have hip1_neg : inner ℝ (qVec1 K_D 0 θ) (-(mkPlane x 0)) = 0 := by
    rw [inner_neg_right, hip1, neg_zero]
  have hip2_neg : inner ℝ (qVec2 K_D 0 θ) (-(mkPlane x 0)) = -φ := by
    rw [inner_neg_right, hip2]
  have hip3_neg : inner ℝ (qVec3 K_D 0 θ) (-(mkPlane x 0)) = φ := by
    rw [inner_neg_right, hip3]; ring
  have h4pi :
      (2 * Real.pi * ((2 : ℝ) : ℂ) / 3 : ℂ) = ((2 * Real.pi - 2 * Real.pi / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have h2pi : (2 * Real.pi * ((1 : ℝ) : ℂ) / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hU_im_eq :
      (tunnelingU K_D 0 θ (mkPlane x 0)).im = (tunnelingU K_D 0 θ (-(mkPlane x 0))).im := by
    rw [tunnelingU_def, tunnelingU_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [qVec_zero, qVec_one, qVec_two, hip1, hip2, hip3,
      hip1_neg, hip2_neg, hip3_neg,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_zero, mul_zero, zero_div, mul_one, Complex.exp_zero]
    rw [exp_neg_I_mul_real, exp_neg_I_mul_real,
      h2pi, h4pi, exp_I_mul_real, exp_I_mul_real]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      cos_two_pi_div_three_val, sin_two_pi_div_three_val]
    simp
    ring
  refine ⟨hip1, ?_⟩
  rw [inner_plane_vals, spinVec_def, gaugeS1_def]
  simp only [mkPlane_apply_zero, mkPlane_apply_one, mul_one, mul_zero, add_zero,
    Complex.sub_im, hU_im_eq, sub_self, mul_zero]

/-- Rotated uniform-twist reciprocal vectors $\vec{q}_1^\theta = q^\theta(-1, 0)$ and
$\vec{q}_{2,3}^\theta = q^\theta(\pm\sqrt{3}/2, 1/2)$. -/
noncomputable def rotatedQVec (K_D θ : ℝ) : Fin 3 → Plane
  | 0 => mkPlane (-2 * K_D * Real.sin (θ / 2)) 0
  | 1 => mkPlane (Real.sqrt 3 * K_D * Real.sin (θ / 2)) (K_D * Real.sin (θ / 2))
  | 2 => mkPlane (-Real.sqrt 3 * K_D * Real.sin (θ / 2)) (K_D * Real.sin (θ / 2))

theorem rotatedQVec_zero (K_D θ : ℝ) :
    rotatedQVec K_D θ 0 = mkPlane (-2 * K_D * Real.sin (θ / 2)) 0 := by
  unfold rotatedQVec; rfl

theorem rotatedQVec_one (K_D θ : ℝ) :
    rotatedQVec K_D θ 1 =
      mkPlane (Real.sqrt 3 * K_D * Real.sin (θ / 2)) (K_D * Real.sin (θ / 2)) := by
  unfold rotatedQVec; rfl

theorem rotatedQVec_two (K_D θ : ℝ) :
    rotatedQVec K_D θ 2 =
      mkPlane (-Real.sqrt 3 * K_D * Real.sin (θ / 2)) (K_D * Real.sin (θ / 2)) := by
  unfold rotatedQVec; rfl

/-- Opposite-sublattice tunneling potential $U^{\mathrm{rot}}(\mathbf{r})$ computed with the
rotated wavevectors and unrotated sublattice phases $e^{i(j-1)2\pi/3}$. -/
noncomputable def rotatedTunnelingU (K_D θ : ℝ) (r : Plane) : ℂ :=
  ∑ j : Fin 3,
    Complex.exp (-Complex.I * (inner ℝ (rotatedQVec K_D θ j) r : ℂ)) *
      Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))

theorem rotatedTunnelingU_def (K_D θ : ℝ) (r : Plane) :
    rotatedTunnelingU K_D θ r =
      ∑ j : Fin 3,
        Complex.exp (-Complex.I * (inner ℝ (rotatedQVec K_D θ j) r : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ)) := by
  unfold rotatedTunnelingU; rfl

/-- Spin gauge field $\mathcal{S}^{\mathrm{rot}}(\mathbf{r})$ produced by `rotatedTunnelingU`. -/
noncomputable def rotatedSpinVec (u ν K_D θ : ℝ) (r : Plane) : Plane :=
  mkPlane
    ((u / (2 * ν)) * (rotatedTunnelingU K_D θ r - rotatedTunnelingU K_D θ (-r)).im)
    ((u / (2 * ν)) * (rotatedTunnelingU K_D θ (-r) - rotatedTunnelingU K_D θ r).re)

theorem rotatedSpinVec_def (u ν K_D θ : ℝ) (r : Plane) :
    rotatedSpinVec u ν K_D θ r =
      mkPlane
        ((u / (2 * ν)) * (rotatedTunnelingU K_D θ r - rotatedTunnelingU K_D θ (-r)).im)
        ((u / (2 * ν)) * (rotatedTunnelingU K_D θ (-r) - rotatedTunnelingU K_D θ r).re) := by
  unfold rotatedSpinVec; rfl

/-- Counterexample refuting boundary orthogonality of $\mathcal{S}_a$ under the rotated
orientation $\vec{q}_1^\theta = q^\theta(-1, 0)$, $\vec{q}_{2,3}^\theta = q^\theta(\pm\sqrt{3}/2,
1/2)$: these wavevectors fail to sum to zero ($\sum_j \vec{q}_j^\theta = q^\theta(-1, 1) \neq 0$),
and at $K_D = 1$, $\theta = \pi/3$, $u = \nu = 1$, and $\mathbf{r} = (-\frac{\pi}{2\sqrt{3}},
\frac{\pi}{2})$ on the second nodal edge $\vec{q}_2^\theta \cdot \mathbf{r} = 0$,
$\mathcal{S}^{\mathrm{rot}}(\mathbf{r})$ has nonzero tangential component $1 +
\sin(\frac{\pi}{2\sqrt{3}}) > 1$ along the edge tangent $(-1, \sqrt{3})$. -/
theorem erratum4_counterexample_rotated_orientation :
    ∃ (u ν K_D θ : ℝ) (r t : Plane),
      rotatedQVec K_D θ 0 + rotatedQVec K_D θ 1 + rotatedQVec K_D θ 2 ≠ 0 ∧
      inner ℝ (rotatedQVec K_D θ 1) r = 0 ∧
      inner ℝ (rotatedQVec K_D θ 1) t = 0 ∧
      inner ℝ (rotatedSpinVec u ν K_D θ r) t ≠ 0 := by
  let ψ : ℝ := Real.pi / (2 * Real.sqrt 3)
  let r : Plane := mkPlane (-ψ) (Real.pi / 2)
  let t : Plane := mkPlane (-1) (Real.sqrt 3)
  have hsin30 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
    have : Real.pi / 3 / 2 = Real.pi / 6 := by ring
    rw [this, Real.sin_pi_div_six]
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hq_sum :
      rotatedQVec 1 (Real.pi / 3) 0 + rotatedQVec 1 (Real.pi / 3) 1 +
        rotatedQVec 1 (Real.pi / 3) 2 ≠ 0 := by
    intro hzero
    have h0 := congr_arg (fun v : Plane ↦ v 0) hzero
    simp only [PiLp.add_apply, PiLp.zero_apply, rotatedQVec_zero, rotatedQVec_one,
      rotatedQVec_two, mkPlane_apply_zero, hsin30] at h0
    norm_num at h0
  have hip0 : inner ℝ (rotatedQVec 1 (Real.pi / 3) 0) r = ψ := by
    rw [inner_plane_vals, rotatedQVec_zero, hsin30]; dsimp [r]; simp
  have hip1 : inner ℝ (rotatedQVec 1 (Real.pi / 3) 1) r = 0 := by
    rw [inner_plane_vals, rotatedQVec_one, hsin30]; dsimp [r, ψ]; simp
    field_simp [hsqrt3_ne]; ring
  have hip2 : inner ℝ (rotatedQVec 1 (Real.pi / 3) 2) r = Real.pi / 2 := by
    rw [inner_plane_vals, rotatedQVec_two, hsin30]; dsimp [r, ψ]; simp
    field_simp [hsqrt3_ne]; ring
  have ht_orth : inner ℝ (rotatedQVec 1 (Real.pi / 3) 1) t = 0 := by
    rw [inner_plane_vals, rotatedQVec_one, hsin30]; dsimp [t]; simp; ring
  have hip0_neg : inner ℝ (rotatedQVec 1 (Real.pi / 3) 0) (-r) = -ψ := by
    rw [inner_neg_right, hip0]
  have hip1_neg : inner ℝ (rotatedQVec 1 (Real.pi / 3) 1) (-r) = 0 := by
    rw [inner_neg_right, hip1, neg_zero]
  have hip2_neg : inner ℝ (rotatedQVec 1 (Real.pi / 3) 2) (-r) = -(Real.pi / 2) := by
    rw [inner_neg_right, hip2]
  have h4pi :
      (2 * Real.pi * ((2 : ℝ) : ℂ) / 3 : ℂ) = ((2 * Real.pi - 2 * Real.pi / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have h2pi : (2 * Real.pi * ((1 : ℝ) : ℂ) / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by
    push_cast; ring
  refine ⟨1, 1, 1, Real.pi / 3, r, t, hq_sum, hip1, ht_orth, ?_⟩
  have hU_im_diff :
      (rotatedTunnelingU 1 (Real.pi / 3) r - rotatedTunnelingU 1 (Real.pi / 3) (-r)).im =
        1 - 2 * Real.sin ψ := by
    rw [rotatedTunnelingU_def, rotatedTunnelingU_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hip0, hip1, hip2, hip0_neg, hip1_neg, hip2_neg,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_zero, mul_zero, zero_div, mul_one, one_mul, Complex.exp_zero]
    rw [exp_neg_I_mul_real, exp_neg_I_mul_real, exp_neg_I_mul_real, exp_neg_I_mul_real,
      h2pi, h4pi, exp_I_mul_real, exp_I_mul_real]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      cos_two_pi_div_three_val, sin_two_pi_div_three_val]
    simp [Complex.sin_ofReal_re]
    ring
  have hU_re_diff :
      (rotatedTunnelingU 1 (Real.pi / 3) (-r) - rotatedTunnelingU 1 (Real.pi / 3) r).re =
        Real.sqrt 3 := by
    rw [rotatedTunnelingU_def, rotatedTunnelingU_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hip0, hip1, hip2, hip0_neg, hip1_neg, hip2_neg,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_zero, mul_zero, zero_div, mul_one, one_mul, Complex.exp_zero]
    rw [exp_neg_I_mul_real, exp_neg_I_mul_real, exp_neg_I_mul_real, exp_neg_I_mul_real,
      h2pi, h4pi, exp_I_mul_real, exp_I_mul_real]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      cos_two_pi_div_three_val, sin_two_pi_div_three_val]
    simp
  rw [inner_plane_vals, rotatedSpinVec_def]
  simp only [mkPlane_apply_zero, mkPlane_apply_one, hU_im_diff, hU_re_diff]
  dsimp [t]
  simp only [mkPlane_apply_zero, mkPlane_apply_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hψ_pos : 0 < ψ := by dsimp [ψ]; positivity
  have hψ_lt_pi : ψ < Real.pi := by
    dsimp [ψ]
    have hsqrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hden : (2 : ℝ) < 2 * Real.sqrt 3 := by linarith
    have hdiv : Real.pi / (2 * Real.sqrt 3) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos zero_lt_two hden
    linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos hψ_lt_pi
  have hid :
      1 / 2 * (1 - 2 * Real.sin ψ) * -1 + 1 / 2 * Real.sqrt 3 * Real.sqrt 3 =
        1 + Real.sin ψ := by
    calc
      1 / 2 * (1 - 2 * Real.sin ψ) * -1 + 1 / 2 * Real.sqrt 3 * Real.sqrt 3 =
          -1 / 2 + Real.sin ψ + 1 / 2 * Real.sqrt 3 ^ 2 := by ring
      _ = -1 / 2 + Real.sin ψ + 1 / 2 * 3 := by rw [h3]
      _ = 1 + Real.sin ψ := by ring
  linarith

/-! ### Erratum 5: Chiral Spin-Coupling Cross-Term in $(2+0)$D (Eq. (10), lines 244–245) -/

private lemma chiralProj_mul_gamma1_mul_chiralProj {s : ℤ} (hs : s = 1 ∨ s = -1) :
    chiralProj s * gamma1 * chiralProj s = 0 := by
  rcases hs with rfl | rfl <;>
    simp only [chiralProj_def, gamma1_def, gamma5_def] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

private lemma chiralProj_mul_gamma2_mul_chiralProj {s : ℤ} (hs : s = 1 ∨ s = -1) :
    chiralProj s * gamma2 * chiralProj s = 0 := by
  rcases hs with rfl | rfl <;>
    simp only [chiralProj_def, gamma2_def, gamma5_def] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

/-- Vanishing of the naive opposite-chirality matrix element
$\bar{\psi}_{-s} \gamma^1 \psi_s = 0$ for every chirality $s \in \{1, -1\}$ and four-spinor
$\psi$ in the chiral basis. -/
theorem chiral_crossTerm_gamma1_eq_zero {s : ℤ} (hs : s = 1 ∨ s = -1) (ψ : Fin 4 → ℂ) :
    diracAdj (chiralProj (-s) *ᵥ ψ) ⬝ᵥ (gamma1 *ᵥ (chiralProj s *ᵥ ψ)) = 0 := by
  have hadj : diracAdj (chiralProj (-s) *ᵥ ψ) = diracAdj ψ ᵥ* chiralProj s := by
    simpa [neg_neg] using diracAdj_chiralProj (-s) ψ
  rw [hadj, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    chiralProj_mul_gamma1_mul_chiralProj hs, Matrix.zero_mulVec, dotProduct_zero]

/-- Vanishing of the naive opposite-chirality matrix element
$\bar{\psi}_{-s} \gamma^2 \psi_s = 0$ for every chirality $s \in \{1, -1\}$ and four-spinor
$\psi$ in the chiral basis. -/
theorem chiral_crossTerm_gamma2_eq_zero {s : ℤ} (hs : s = 1 ∨ s = -1) (ψ : Fin 4 → ℂ) :
    diracAdj (chiralProj (-s) *ᵥ ψ) ⬝ᵥ (gamma2 *ᵥ (chiralProj s *ᵥ ψ)) = 0 := by
  have hadj : diracAdj (chiralProj (-s) *ᵥ ψ) = diracAdj ψ ᵥ* chiralProj s := by
    simpa [neg_neg] using diracAdj_chiralProj (-s) ψ
  rw [hadj, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    chiralProj_mul_gamma2_mul_chiralProj hs, Matrix.zero_mulVec, dotProduct_zero]

/-- Non-vanishing of the true $(2+0)$D Euclidean spin-chiral cross-term
$s\,\bar{\psi}_{-s}(\mathcal{S}_1 \gamma^0\gamma^2 - \mathcal{S}_2 \gamma^0\gamma^1)\psi_s$
at $s = 1$, $\mathcal{S}_1 = 1$, $\mathcal{S}_2 = 0$, and $\psi = (1, 0, 0, 1)^{\mathsf{T}}$. -/
theorem erratum5_true_crossTerm_nonzero :
    ∃ (s : ℤ) (S1 S2 : ℝ) (ψ : Fin 4 → ℂ),
      (s = 1 ∨ s = -1) ∧
      (s : ℂ) * (diracAdj (chiralProj (-s) *ᵥ ψ) ⬝ᵥ
        ((S1 : ℂ) • ((gamma0 * gamma2) *ᵥ (chiralProj s *ᵥ ψ)) -
          (S2 : ℂ) • ((gamma0 * gamma1) *ᵥ (chiralProj s *ᵥ ψ)))) ≠ 0 := by
  refine ⟨1, 1, 0, fun i ↦ if i = 0 ∨ i = 3 then 1 else 0, Or.inl rfl, ?_⟩
  simp [diracAdj_def, chiralProj_def, gamma0_def, gamma2_def, gamma5_def, Matrix.mul_apply,
    Matrix.mulVec, Matrix.vecMul, Matrix.one_apply, Fin.sum_univ_four, dotProduct]

/-! ### Erratum 6: Non-Vanishing of $\mathcal{S}_a$ on the Hexagonal Bisector (Fig. 2(c)) -/

/-- Counterexample refuting identical vanishing of $\mathcal{S}_a$ on the hexagonal boundary
$\mathbf{q}_1^\theta \cdot \mathbf{r} = 2\pi/3$: at $u = \nu = K_D = 1$, $\omega = 0$,
$\theta = \pi/3$, and $\mathbf{r} = (0, -2\pi/3)$, we have
$\mathbf{q}_1^\theta \cdot \mathbf{r} = 2\pi/3$ while
$\mathcal{S}_1(\mathbf{r}) = -\sqrt{3} \neq 0$. -/
theorem erratum6_hexagonal_bisector_counterexample :
    ∃ (u ν K_D θ : ℝ) (r : Plane),
      0 < u ∧ 0 < ν ∧ 0 < K_D ∧ 0 < θ ∧ θ < Real.pi ∧
      inner ℝ (qVec1 K_D 0 θ) r = 2 * Real.pi / 3 ∧
      gaugeS1 u ν K_D 0 θ r ≠ 0 := by
  let r : Plane := mkPlane 0 (-2 * Real.pi / 3)
  refine ⟨1, 1, 1, Real.pi / 3, r, zero_lt_one, zero_lt_one, zero_lt_one,
    by positivity, by linarith [Real.pi_pos], ?_, ?_⟩
  · have hsin30 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
      have : Real.pi / 3 / 2 = Real.pi / 6 := by ring
      rw [this, Real.sin_pi_div_six]
    have hq1 : qVec1 1 0 (Real.pi / 3) = mkPlane 0 (-1) := by
      rw [qVec1_def, zero_div, Real.sinh_zero, hsin30]
      norm_num
    rw [inner_plane_vals, hq1]
    dsimp [r]
    simp only [mkPlane_apply_zero, mkPlane_apply_one]
    ring
  · have hsin30 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
      have : Real.pi / 3 / 2 = Real.pi / 6 := by ring
      rw [this, Real.sin_pi_div_six]
    have hq1 : qVec1 1 0 (Real.pi / 3) = mkPlane 0 (-1) := by
      rw [qVec1_def, zero_div, Real.sinh_zero, hsin30]
      norm_num
    have hq2 : qVec2 1 0 (Real.pi / 3) = mkPlane (Real.sqrt 3 / 2) (1 / 2) := by
      rw [qVec2_def, hq1, rot120_def, mkPlane_apply_zero, mkPlane_apply_one]
      ext i
      match i with
      | 0 => simp [mkPlane_apply_zero]
      | 1 => simp [mkPlane_apply_one]
    have hq3 : qVec3 1 0 (Real.pi / 3) = mkPlane (-Real.sqrt 3 / 2) (1 / 2) := by
      rw [qVec3_def, hq2, rot120_def, mkPlane_apply_zero, mkPlane_apply_one]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ext i
      match i with
      | 0 => simp [mkPlane_apply_zero]; norm_num; ring
      | 1 => simp [mkPlane_apply_one]; linear_combination (1 / 4 : ℝ) * h3
    have hip1 : inner ℝ (qVec1 1 0 (Real.pi / 3)) r = 2 * Real.pi / 3 := by
      rw [inner_plane_vals, hq1]; dsimp [r]; simp; ring
    have hip2 : inner ℝ (qVec2 1 0 (Real.pi / 3)) r = -(Real.pi / 3) := by
      rw [inner_plane_vals, hq2]; dsimp [r]; simp; ring
    have hip3 : inner ℝ (qVec3 1 0 (Real.pi / 3)) r = -(Real.pi / 3) := by
      rw [inner_plane_vals, hq3]; dsimp [r]; simp; ring
    have h4pi :
        (2 * Real.pi * ((2 : ℝ) : ℂ) / 3 : ℂ) = ((2 * Real.pi - 2 * Real.pi / 3 : ℝ) : ℂ) := by
      push_cast; ring
    have h2pi : (2 * Real.pi * ((1 : ℝ) : ℂ) / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) := by
      push_cast; ring
    have hcos4 : Real.cos (2 * Real.pi - 2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [Real.cos_two_pi_sub, cos_two_pi_div_three_val]
    rw [gaugeS1_eq_sum, Fin.sum_univ_three]
    simp only [qVec_zero, qVec_one, qVec_two, hip1, hip2, hip3,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      mul_zero, zero_div, Real.cos_zero, mul_one,
      Real.sin_neg, Real.sin_pi_div_three, sin_two_pi_div_three_val,
      cos_two_pi_div_three_val]
    rw [show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, hcos4]
    intro hzero
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
    exact hsqrt3_ne (by linarith)

end Papers.arxiv_2301_00824
