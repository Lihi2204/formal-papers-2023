module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06317.GammaBinomDerivs

/-!
# Type IV Variant Euler Harmonic Sums

Formalizes repaired Theorem `\ref{Theorem2.11}` (`\eqref{Th211-eq}`), its shifted
$(p + n + k)^{m + 1}$ counterpart, the higher-order derivative formula for `cubicZetaPsi` ($g$),
and repaired Corollary `\ref{Cor2.12}` (`\eqref{Cor2.12-eq}`) of Batir and Choi,
*Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`).

## Main declarations

* `Papers.arxiv_2301_06317.hasSum_typeFour_euler_sum`,
  `Papers.arxiv_2301_06317.tsum_typeFour_euler_sum`: repaired Theorem `\ref{Theorem2.11}`
  (`\eqref{Th211-eq}`) for $m \ge 1$, $n \in \mathbb{N}$, and $p \in \mathbb{C} \setminus
  \mathbb{Z}_{\le 0}$ with denominator $(p + n + k)^m$ and $(m - 1)$-th $s$-derivatives.
* `Papers.arxiv_2301_06317.hasSum_typeFour_euler_sum_succ`,
  `Papers.arxiv_2301_06317.tsum_typeFour_euler_sum_succ`: $(p + n + k)^{m + 1}$ variant for
  all $m, n \in \mathbb{N}$ with $m$-th $s$-derivatives.
* `Papers.arxiv_2301_06317.iteratedDeriv_cubicZetaPsi`: exact formula for $g^{(\ell)}(z)$
  ($\ell \ge 1$, `main.tex` L1126–1131).
* `Papers.arxiv_2301_06317.hasSum_quadratic_harmonic_diff_div_mul_add_pow`,
  `Papers.arxiv_2301_06317.tsum_quadratic_harmonic_diff_div_mul_add_pow`: repaired Corollary
  `\ref{Cor2.12}` (`\eqref{Cor2.12-eq}`).

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 3, `\ref{Theorem2.11}` (`\eqref{Th211-eq}`):
    `hasSum_typeFour_euler_sum`, `tsum_typeFour_euler_sum`, `hasSum_typeFour_euler_sum_succ`,
    `tsum_typeFour_euler_sum_succ`.
  - Section 3, `\ref{Cor2.12}` (`\eqref{Cor2.12-eq}`, L1110–1140):
    `iteratedDeriv_cubicZetaPsi`, `hasSum_quadratic_harmonic_diff_div_mul_add_pow`,
    `tsum_quadratic_harmonic_diff_div_mul_add_pow`.

## Formalization notes

* `\ref{Theorem2.11}` (`\eqref{Th211-eq}`, L1077–1098): in `arXiv:2301.06317v1`, the denominators
  carry $(p + n + k)^m$ and $(p + k)^m$ ($m \ge 1$) while the mixed partial derivatives on the
  right-hand side are written with $\partial^m / \partial z^m$ instead of
  $\partial^{m - 1} / \partial z^{m - 1}$. Using $\partial^{m - 1} / \partial s^{m - 1}$ matches
  the stated $(p + n + k)^m$ denominator and signs; equivalently, using
  $\partial^m / \partial s^m$ yields denominator $(p + n + k)^{m + 1}$ with negated derivative
  signs (`hasSum_typeFour_euler_sum_succ`).
* `\ref{Cor2.12}` (`\eqref{Cor2.12-eq}`, L1108–1140): in `arXiv:2301.06317v1`, the formula is
  printed as $\sum_{\ell=0}^m \binom{m}{\ell} (-1)^{m-\ell} \frac{(m-\ell)!}{z^{m-\ell+1}}
  g^{(\ell)}(p)$ with a stray variable $z$, wrong upper summation limit $m$, missing factor
  $-\frac{1}{3}$, and inverted $\ell$-dependent weights. Evaluating the $(m - 1)$-th derivative of
  $g(s) / s$ at $s = p$ gives $-\frac{1}{3} \sum_{\ell=0}^{m-1} \frac{(-1)^\ell}{\ell!\,
  p^{m - \ell}} g^{(\ell)}(p)$.
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators ContDiff

/-! ### Private analytic and combinatorial helpers -/

private theorem nonpole_nat_add_one (n m : ℕ) : (n : ℂ) + 1 ≠ -(m : ℂ) := by
  intro hm
  have hre := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

private theorem nonpole_of_forall_add_nat {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (k : ℕ) :
    p ≠ -(k : ℂ) := fun h ↦ hp k (by linear_combination h)

private theorem nonpole_add_one_of_forall_add_nat {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (k : ℕ) : p + 1 + (k : ℂ) ≠ 0 := by
  intro h
  exact hp (k + 1) (by push_cast; linear_combination h)

private theorem isOpen_forall_ne_neg_nat : IsOpen {s : ℂ | ∀ k : ℕ, s ≠ -(k : ℂ)} := by
  have heq : {s : ℂ | ∀ k : ℕ, s ≠ -(k : ℂ)} =
      (fun s : ℂ ↦ s) ⁻¹' {s : ℂ | ∀ k : ℕ, s + (k : ℂ) ≠ 0} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h k hk <;> exact h k (by linear_combination hk)
  rw [heq]
  exact Complex.isOpen_forall_add_natCast_ne_zero

private theorem iteratedDeriv_inv (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv r (fun s : ℂ ↦ s⁻¹) z = (-1 : ℂ) ^ r * (r.factorial : ℂ) * z⁻¹ ^ (r + 1) := by
  have h1 := iteratedDerivWithin_one_div (𝕜 := ℂ) r isOpen_ne hz
  rw [iteratedDerivWithin_of_isOpen isOpen_ne hz] at h1
  dsimp only at h1
  have heq : (fun s : ℂ ↦ s⁻¹) = fun s : ℂ ↦ (1 : ℂ) / s := funext fun s ↦ by rw [one_div]
  rw [heq, h1]
  have hzpow : z ^ (-1 - (r : ℤ)) = z⁻¹ ^ (r + 1) := by
    rw [show (-1 - (r : ℤ) : ℤ) = -((r + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow]
  rw [hzpow]

private theorem iteratedDeriv_polygamma_add_one (l k : ℕ) (z : ℂ) :
    iteratedDeriv l (fun w : ℂ ↦ Complex.polygamma k (w + 1)) z =
      Complex.polygamma (l + k) (z + 1) := by
  have hcomp := congrFun (iteratedDeriv_comp_add_const l (Complex.polygamma k) 1) z
  rw [hcomp]
  clear hcomp
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    have hderiv : deriv (Complex.polygamma k) = Complex.polygamma (k + 1) :=
      funext fun w ↦ (Complex.polygamma_succ k w).symm
    rw [congrFun (iteratedDeriv_succ' (n := l) (f := Complex.polygamma k)) (z + 1),
      hderiv, ih (k + 1), show l + (k + 1) = l + 1 + k by omega]

private theorem iteratedDeriv_digamma_add_one (l : ℕ) (z : ℂ) :
    iteratedDeriv l (fun w : ℂ ↦ Complex.digamma (w + 1)) z = Complex.polygamma l (z + 1) := by
  have h := iteratedDeriv_polygamma_add_one l 0 z
  simp only [add_zero, Complex.polygamma_zero] at h
  exact h

private theorem contDiffAt_polygamma_add_one_of {z : ℂ} (hz : ∀ k : ℕ, z + 1 + (k : ℂ) ≠ 0)
    (k : ℕ) (r : ℕ∞) : ContDiffAt ℂ r (fun s : ℂ ↦ Complex.polygamma k (s + 1)) z := by
  have ha := Complex.analyticAt_polygamma k hz
  have hadd : AnalyticAt ℂ (fun s : ℂ ↦ s + 1) z := analyticAt_id.add analyticAt_const
  exact (AnalyticAt.comp (f := fun s : ℂ ↦ s + 1) ha hadd).contDiffAt.of_le le_top

private theorem contDiffAt_digamma_add_one_of {z : ℂ} (hz : ∀ k : ℕ, z + 1 + (k : ℂ) ≠ 0)
    (r : ℕ∞) : ContDiffAt ℂ r (fun s : ℂ ↦ Complex.digamma (s + 1)) z := by
  simpa [funext Complex.polygamma_zero] using contDiffAt_polygamma_add_one_of hz 0 r

private theorem contDiffAt_inv {p : ℂ} (hp : p ≠ 0) (r : ℕ∞) :
    ContDiffAt ℂ r (fun s : ℂ ↦ s⁻¹) p :=
  (analyticAt_id.inv hp).contDiffAt.of_le le_top

private theorem contDiffAt_cubicZetaPsi {z : ℂ} (hz : ∀ k : ℕ, z + 1 + (k : ℂ) ≠ 0) (r : ℕ∞) :
    ContDiffAt ℂ r cubicZetaPsi z := by
  have hdig := contDiffAt_digamma_add_one_of hz r
  have hpg1 := contDiffAt_polygamma_add_one_of hz 1 r
  have hpg2 := contDiffAt_polygamma_add_one_of hz 2 r
  have heq : cubicZetaPsi = fun s : ℂ ↦
      (-(Real.eulerMascheroniConstant : ℂ) ^ 3) -
        3 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 2 - 2 * riemannZeta 3 -
        3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) * Complex.digamma (s + 1) +
        3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 1 (s + 1) -
        Complex.polygamma 2 (s + 1) +
        3 * Complex.digamma (s + 1) * Complex.polygamma 1 (s + 1) -
        3 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma (s + 1) ^ 2 -
        Complex.digamma (s + 1) ^ 3 := funext cubicZetaPsi_def
  rw [heq]
  exact (((((((contDiffAt_const.sub (contDiffAt_const.mul hdig)).add
    (contDiffAt_const.mul hpg1)).sub hpg2).add
    ((contDiffAt_const.mul hdig).mul hpg1)).sub
    (contDiffAt_const.mul (hdig.pow 2)))).sub (hdig.pow 3))

private theorem choose_mul_sub_factorial_div_factorial (m j : ℕ) (hj : j ≤ m) :
    (m.choose j : ℂ) * ((m - j).factorial : ℂ) / (m.factorial : ℂ) = (j.factorial : ℂ)⁻¹ := by
  have hnat := Nat.choose_mul_factorial_mul_factorial hj
  have hc : (m.choose j : ℂ) * (j.factorial : ℂ) * ((m - j).factorial : ℂ) =
      (m.factorial : ℂ) := by exact_mod_cast hnat
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hm_ne, hj_ne]
  linear_combination hc

private theorem neg_one_pow_mul_neg_one_pow_sub (m j : ℕ) (hj : j ≤ m) :
    (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j) = (-1 : ℂ) ^ j := by
  have hpow : (-1 : ℂ) ^ (m + (m - j) + j) = 1 := by
    rw [show m + (m - j) + j = 2 * m by omega, pow_mul]
    norm_num
  have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j)
      = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by rw [hsq, mul_one]
    _ = (-1 : ℂ) ^ (m + (m - j) + j) * (-1 : ℂ) ^ j := by
        rw [← pow_add, ← pow_add]; ring
    _ = (-1 : ℂ) ^ j := by rw [hpow, one_mul]

/-! ### Repaired Theorem `\ref{Theorem2.11}` (`\eqref{Th211-eq}`) and `(p + n + k)^{m+1}` variant -/

/-- **Repaired Theorem `\ref{Theorem2.11}` (`\eqref{Th211-eq}`)** (series form):
for $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$, $m \ge 1$, and $n \in \mathbb{N}$,
$$\sum_{k=1}^{\infty} \frac{H_{k-1}^2 - H_{k-1}^{(2)}}{k(p+n+k)^m\binom{n+k}{k}} =
\frac{(-1)^n}{3} \sum_{k=0}^{n} \frac{(-1)^k}{(p+k)^m} \binom{n}{k}
\big(\mathrm{cubicHarmonicCombo}(n) - \mathrm{cubicHarmonicCombo}(n - k)\big)$$
$$+ \frac{(-1)^{m+n}(H_n^2 + H_n^{(2)})}{(m-1)!}
\frac{\partial}{\partial x} \frac{\partial^{m-1}}{\partial s^{m-1}}
\frac{\Gamma(x+1)\Gamma(s)}{\Gamma(x+s+1)}\bigg|_{x=n,\,s=p}
- \frac{(-1)^{m+n} H_n}{(m-1)!}
\frac{\partial^2}{\partial x^2} \frac{\partial^{m-1}}{\partial s^{m-1}}
\frac{\Gamma(x+1)\Gamma(s)}{\Gamma(x+s+1)}\bigg|_{x=n,\,s=p}$$
$$+ \frac{(-1)^{m+n}}{3(m-1)!}
\frac{\partial^3}{\partial x^3} \frac{\partial^{m-1}}{\partial s^{m-1}}
\frac{\Gamma(x+1)\Gamma(s)}{\Gamma(x+s+1)}\bigg|_{x=n,\,s=p}.$$
(Repairs the $s$-derivative order $m \mapsto m - 1$ matching denominator $(p + n + k)^m$.) -/
theorem hasSum_typeFour_euler_sum {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (n : ℕ) :
    HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / (((k + 1 : ℕ) : ℂ) *
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ m * ((n + k + 1).choose (k + 1) : ℂ)))
      ((-1 : ℂ) ^ n / 3 * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ m *
          (n.choose k : ℂ) * (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) +
        (-1 : ℂ) ^ (m + n) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) /
          ((m - 1).factorial : ℂ) * betaMixedDerivShift 1 (m - 1) (n : ℂ) p -
        (-1 : ℂ) ^ (m + n) * (harmonic n : ℂ) / ((m - 1).factorial : ℂ) *
          betaMixedDerivShift 2 (m - 1) (n : ℂ) p +
        (-1 : ℂ) ^ (m + n) / (3 * ((m - 1).factorial : ℂ)) *
          betaMixedDerivShift 3 (m - 1) (n : ℂ) p) := by
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hx_re : -(((m - 1 : ℕ) : ℝ) + 1) < ((n : ℂ)).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (m - 1)]
  have h3 := hasSum_iteratedDeriv_betaKernel_binom_series (x := (n : ℂ)) (p := p) 3 (m - 1)
    hx_re (nonpole_nat_add_one n) hp
  have h2 := hasSum_iteratedDeriv_betaKernel_binom_series (x := (n : ℂ)) (p := p) 2 (m - 1)
    hx_re (nonpole_nat_add_one n) hp
  have h1 := hasSum_iteratedDeriv_betaKernel_binom_series (x := (n : ℂ)) (p := p) 1 (m - 1)
    hx_re (nonpole_nat_add_one n) hp
  simp only [iteratedDeriv_one] at h1
  have hL3_raw := (h3.sub (h2.mul_left (3 * (harmonic n : ℂ)))).add
    (h1.mul_left (3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2)))
  rw [hm_sub] at hL3_raw
  have hL3 : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ m *
        (iteratedDeriv 3 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) -
          3 * (harmonic n : ℂ) *
            iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) +
          3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
            deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ)))
      ((-1 : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ) *
        (betaMixedDerivShift 3 (m - 1) (n : ℂ) p -
          3 * (harmonic n : ℂ) * betaMixedDerivShift 2 (m - 1) (n : ℂ) p +
          3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
            betaMixedDerivShift 1 (m - 1) (n : ℂ) p)) := by
    convert hL3_raw using 1
    · ext k; ring
    · ring
  have hsplit := ((hasSum_nat_add_iff' (n + 1)).mpr hL3).mul_left (-((-1 : ℂ) ^ n) / 3)
  have hhead : (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ m *
        (iteratedDeriv 3 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) -
          3 * (harmonic n : ℂ) *
            iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) +
          3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
            deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ))) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ m * (n.choose k : ℂ) *
        (cubicHarmonicCombo n - cubicHarmonicCombo (n - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [L3_gammaChoose_nat_head (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring
  rw [hhead] at hsplit
  have hrhs : -((-1 : ℂ) ^ n) / 3 *
        ((-1 : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ) *
          (betaMixedDerivShift 3 (m - 1) (n : ℂ) p -
            3 * (harmonic n : ℂ) * betaMixedDerivShift 2 (m - 1) (n : ℂ) p +
            3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
              betaMixedDerivShift 1 (m - 1) (n : ℂ) p) -
          ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ m * (n.choose k : ℂ) *
            (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) =
      (-1 : ℂ) ^ n / 3 * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ m *
          (n.choose k : ℂ) * (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) +
        (-1 : ℂ) ^ (m + n) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) /
          ((m - 1).factorial : ℂ) * betaMixedDerivShift 1 (m - 1) (n : ℂ) p -
        (-1 : ℂ) ^ (m + n) * (harmonic n : ℂ) / ((m - 1).factorial : ℂ) *
          betaMixedDerivShift 2 (m - 1) (n : ℂ) p +
        (-1 : ℂ) ^ (m + n) / (3 * ((m - 1).factorial : ℂ)) *
          betaMixedDerivShift 3 (m - 1) (n : ℂ) p := by
    have hpow : -((-1 : ℂ) ^ n * (-1 : ℂ) ^ (m - 1)) = (-1 : ℂ) ^ (m + n) := by
      rw [show m + n = n + (m - 1) + 1 by omega, pow_succ, pow_add]
      ring
    have hfac_ne : ((m - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (m - 1).factorial_ne_zero
    field_simp [hfac_ne]
    linear_combination (betaMixedDerivShift 3 (m - 1) (n : ℂ) p -
      3 * (harmonic n : ℂ) * betaMixedDerivShift 2 (m - 1) (n : ℂ) p +
      3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
        betaMixedDerivShift 1 (m - 1) (n : ℂ) p) * hpow
  rw [hrhs] at hsplit
  refine hsplit.congr_fun fun k ↦ ?_
  have hidx : k + (n + 1) = n + 1 + k := by omega
  have hidx' : k + (n + 1) = n + k + 1 := by omega
  have hkk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hnn : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign : -((-1 : ℂ) ^ n) * (-1 : ℂ) ^ (n + k + 1) * (-1 : ℂ) ^ k = 1 := by
    rw [show n + k + 1 = (n + k) + 1 by omega, pow_succ, pow_add]
    calc -((-1 : ℂ) ^ n) * (((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) * -1) * (-1 : ℂ) ^ k
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by ring
      _ = 1 := by rw [hnn, hkk, mul_one]
  have hne1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hne2 : (p + ((n + k + 1 : ℕ) : ℂ)) ^ m ≠ 0 := pow_ne_zero m (hp (n + k + 1))
  have hne3 : ((n + k + 1).choose (k + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hidx, L3_gammaChoose_nat_tail n k, ← hidx, hidx']
  simp only [show n + (k + 1) = n + k + 1 by omega]
  have hfactor : (-((-1 : ℂ) ^ n) / 3 * ((-1 : ℂ) ^ (n + k + 1) /
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ m * (3 * (-1 : ℂ) ^ k *
          ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
          (((k + 1 : ℕ) : ℂ) * ((n + k + 1).choose (k + 1) : ℂ))))) =
      (-((-1 : ℂ) ^ n) * (-1 : ℂ) ^ (n + k + 1) * (-1 : ℂ) ^ k) *
        (((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / (((k + 1 : ℕ) : ℂ) *
          (p + ((n + k + 1 : ℕ) : ℂ)) ^ m * ((n + k + 1).choose (k + 1) : ℂ))) := by
    field_simp [hne1, hne2, hne3]
  rw [hfactor, hsign, one_mul]

/-- **Repaired Theorem `\ref{Theorem2.11}` (`\eqref{Th211-eq}`)** (`tsum` form). -/
theorem tsum_typeFour_euler_sum {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (n : ℕ) :
    (∑' k : ℕ, ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / (((k + 1 : ℕ) : ℂ) *
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ m * ((n + k + 1).choose (k + 1) : ℂ))) =
      ((-1 : ℂ) ^ n / 3 * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ m *
          (n.choose k : ℂ) * (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) +
        (-1 : ℂ) ^ (m + n) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) /
          ((m - 1).factorial : ℂ) * betaMixedDerivShift 1 (m - 1) (n : ℂ) p -
        (-1 : ℂ) ^ (m + n) * (harmonic n : ℂ) / ((m - 1).factorial : ℂ) *
          betaMixedDerivShift 2 (m - 1) (n : ℂ) p +
        (-1 : ℂ) ^ (m + n) / (3 * ((m - 1).factorial : ℂ)) *
          betaMixedDerivShift 3 (m - 1) (n : ℂ) p) :=
  (hasSum_typeFour_euler_sum hp hm n).tsum_eq

/-- **Theorem `\ref{Theorem2.11}` (`(p + n + k)^{m + 1}` variant)** (series form):
applying `hasSum_typeFour_euler_sum` at `m + 1` gives the $(p + n + k)^{m + 1}$ series in
terms of the $m$-th $s$-derivatives of `betaKernel`, with negated derivative signs
$(-1)^{m + 1 + n} = -(-1)^{m + n}$. -/
theorem hasSum_typeFour_euler_sum_succ {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m n : ℕ) :
    HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / (((k + 1 : ℕ) : ℂ) *
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ (m + 1) * ((n + k + 1).choose (k + 1) : ℂ)))
      ((-1 : ℂ) ^ n / 3 * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k /
          (p + (k : ℂ)) ^ (m + 1) * (n.choose k : ℂ) *
          (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) -
        (-1 : ℂ) ^ (m + n) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) / (m.factorial : ℂ) *
          betaMixedDerivShift 1 m (n : ℂ) p +
        (-1 : ℂ) ^ (m + n) * (harmonic n : ℂ) / (m.factorial : ℂ) *
          betaMixedDerivShift 2 m (n : ℂ) p -
        (-1 : ℂ) ^ (m + n) / (3 * (m.factorial : ℂ)) *
          betaMixedDerivShift 3 m (n : ℂ) p) := by
  have h := hasSum_typeFour_euler_sum hp (by omega : 1 ≤ m + 1) n
  simp only [Nat.add_sub_cancel] at h
  have hpow : (-1 : ℂ) ^ (m + 1 + n) = -(-1 : ℂ) ^ (m + n) := by
    rw [show m + 1 + n = (m + n) + 1 by omega, pow_succ]
    ring
  rw [hpow] at h
  convert h using 1
  ring

/-- **Theorem `\ref{Theorem2.11}` (`(p + n + k)^{m + 1}` variant)** (`tsum` form). -/
theorem tsum_typeFour_euler_sum_succ {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m n : ℕ) :
    (∑' k : ℕ, ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / (((k + 1 : ℕ) : ℂ) *
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ (m + 1) * ((n + k + 1).choose (k + 1) : ℂ))) =
      ((-1 : ℂ) ^ n / 3 * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k /
          (p + (k : ℂ)) ^ (m + 1) * (n.choose k : ℂ) *
          (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) -
        (-1 : ℂ) ^ (m + n) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) / (m.factorial : ℂ) *
          betaMixedDerivShift 1 m (n : ℂ) p +
        (-1 : ℂ) ^ (m + n) * (harmonic n : ℂ) / (m.factorial : ℂ) *
          betaMixedDerivShift 2 m (n : ℂ) p -
        (-1 : ℂ) ^ (m + n) / (3 * (m.factorial : ℂ)) *
          betaMixedDerivShift 3 m (n : ℂ) p) :=
  (hasSum_typeFour_euler_sum_succ hp m n).tsum_eq

/-! ### Higher-order derivatives of `cubicZetaPsi` and Repaired Corollary `\ref{Cor2.12}` -/

/-- Exact formula for the $\ell$-th derivative $g^{(\ell)}(z)$ (`iteratedDeriv l cubicZetaPsi z`)
for $\ell \ge 1$ and $z + 1 \notin \mathbb{Z}_{\le 0}$ (`main.tex` L1126–1131). -/
theorem iteratedDeriv_cubicZetaPsi {l : ℕ} (hl : 1 ≤ l) {z : ℂ}
    (hz : ∀ k : ℕ, z + 1 + (k : ℂ) ≠ 0) :
    iteratedDeriv l cubicZetaPsi z =
      -3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) *
          Complex.polygamma l (z + 1) +
        3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma (l + 1) (z + 1) -
        Complex.polygamma (l + 2) (z + 1) +
        3 * ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) *
          Complex.polygamma (j + 1) (z + 1) * Complex.polygamma (l - j) (z + 1) -
        3 * (Real.eulerMascheroniConstant : ℂ) * ∑ j ∈ Finset.range (l + 1),
          (l.choose j : ℂ) * Complex.polygamma j (z + 1) * Complex.polygamma (l - j) (z + 1) -
        ∑ k ∈ Finset.range (l + 1), (l.choose k : ℂ) *
          (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
            Complex.polygamma j (z + 1) * Complex.polygamma (k - j) (z + 1)) *
          Complex.polygamma (l - k) (z + 1) := by
  have hdig := contDiffAt_digamma_add_one_of hz l
  have hpg1 := contDiffAt_polygamma_add_one_of hz 1 l
  have hpg2 := contDiffAt_polygamma_add_one_of hz 2 l
  have hconst_zero : ∀ c : ℂ, iteratedDeriv l (fun _ : ℂ ↦ c) z = 0 := fun c ↦ by
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ by omega]
  have h0 : ContDiffAt ℂ l (fun _ : ℂ ↦ -(Real.eulerMascheroniConstant : ℂ) ^ 3 -
      3 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 2 - 2 * riemannZeta 3) z :=
    contDiffAt_const
  have h1 : ContDiffAt ℂ l (fun s : ℂ ↦
      3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) *
        Complex.digamma (s + 1)) z := contDiffAt_const.mul hdig
  have h2 : ContDiffAt ℂ l (fun s : ℂ ↦
      3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 1 (s + 1)) z :=
    contDiffAt_const.mul hpg1
  have h4 : ContDiffAt ℂ l (fun s : ℂ ↦
      3 * (Complex.polygamma 1 (s + 1) * Complex.digamma (s + 1))) z :=
    contDiffAt_const.mul (hpg1.mul hdig)
  have h5 : ContDiffAt ℂ l (fun s : ℂ ↦
      3 * (Real.eulerMascheroniConstant : ℂ) *
        (Complex.digamma (s + 1) * Complex.digamma (s + 1))) z :=
    contDiffAt_const.mul (hdig.mul hdig)
  have h6 : ContDiffAt ℂ l (fun s : ℂ ↦
      (Complex.digamma (s + 1) * Complex.digamma (s + 1)) * Complex.digamma (s + 1)) z :=
    (hdig.mul hdig).mul hdig
  have heq : cubicZetaPsi = fun s : ℂ ↦
      (-(Real.eulerMascheroniConstant : ℂ) ^ 3 -
          3 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 2 - 2 * riemannZeta 3) -
        3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) *
          Complex.digamma (s + 1) +
        3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 1 (s + 1) -
        Complex.polygamma 2 (s + 1) +
        3 * (Complex.polygamma 1 (s + 1) * Complex.digamma (s + 1)) -
        3 * (Real.eulerMascheroniConstant : ℂ) *
          (Complex.digamma (s + 1) * Complex.digamma (s + 1)) -
        (Complex.digamma (s + 1) * Complex.digamma (s + 1)) * Complex.digamma (s + 1) := by
    ext s
    rw [cubicZetaPsi_def]
    ring
  have h_sq : ∀ k : ℕ,
      iteratedDeriv k (fun s : ℂ ↦ Complex.digamma (s + 1) * Complex.digamma (s + 1)) z =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
          Complex.polygamma j (z + 1) * Complex.polygamma (k - j) (z + 1) := by
    intro k
    have hdig_k := contDiffAt_digamma_add_one_of hz k
    rw [iteratedDeriv_fun_mul hdig_k hdig_k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_digamma_add_one j z, iteratedDeriv_digamma_add_one (k - j) z]
  have h_pg_dig :
      iteratedDeriv l (fun s : ℂ ↦ Complex.polygamma 1 (s + 1) * Complex.digamma (s + 1)) z =
        ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) *
          Complex.polygamma (j + 1) (z + 1) * Complex.polygamma (l - j) (z + 1) := by
    rw [iteratedDeriv_fun_mul hpg1 hdig]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_polygamma_add_one j 1 z, iteratedDeriv_digamma_add_one (l - j) z]
  have h_cube :
      iteratedDeriv l (fun s : ℂ ↦
          (Complex.digamma (s + 1) * Complex.digamma (s + 1)) * Complex.digamma (s + 1)) z =
        ∑ k ∈ Finset.range (l + 1), (l.choose k : ℂ) *
          (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
            Complex.polygamma j (z + 1) * Complex.polygamma (k - j) (z + 1)) *
          Complex.polygamma (l - k) (z + 1) := by
    rw [iteratedDeriv_fun_mul (hdig.mul hdig) hdig]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h_sq k, iteratedDeriv_digamma_add_one (l - k) z]
  rw [heq,
    iteratedDeriv_fun_sub (((((h0.sub h1).add h2).sub hpg2).add h4).sub h5) h6,
    iteratedDeriv_fun_sub ((((h0.sub h1).add h2).sub hpg2).add h4) h5,
    iteratedDeriv_fun_add (((h0.sub h1).add h2).sub hpg2) h4,
    iteratedDeriv_fun_sub ((h0.sub h1).add h2) hpg2,
    iteratedDeriv_fun_add (h0.sub h1) h2,
    iteratedDeriv_fun_sub h0 h1,
    hconst_zero, zero_sub,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_digamma_add_one l z,
    iteratedDeriv_polygamma_add_one l 1 z,
    iteratedDeriv_polygamma_add_one l 2 z,
    h_pg_dig, h_sq l, h_cube]
  ring

/-- **Repaired Corollary `\ref{Cor2.12}` (`\eqref{Cor2.12-eq}`)** (series form):
for $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ and $m \ge 1$,
$$\sum_{k=1}^{\infty} \frac{H_{k-1}^2 - H_{k-1}^{(2)}}{k (p + k)^m} =
-\frac{1}{3} \sum_{\ell=0}^{m-1} \frac{(-1)^\ell}{\ell!\,p^{m - \ell}} g^{(\ell)}(p),$$
where $g(z)$ is `cubicZetaPsi z`.
(Repairs the stray variable $z$, upper index $m$, missing factor $-\frac{1}{3}$, and inverted
$\ell$-weights in `arXiv:2301.06317v1`.) -/
theorem hasSum_quadratic_harmonic_diff_div_mul_add_pow {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
        (((k + 1 : ℕ) : ℂ) * (p + ((k + 1 : ℕ) : ℂ)) ^ m))
      (-(1 / 3 : ℂ) * ∑ l ∈ Finset.range m,
        (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l)) * iteratedDeriv l cubicZetaPsi p) := by
  have hthm := hasSum_typeFour_euler_sum hp hm 0
  have hp0 : p ≠ 0 := by simpa using hp 0
  have hp_ne : ∀ k : ℕ, p ≠ -(k : ℂ) := nonpole_of_forall_add_nat hp
  have hcomm : betaMixedDerivShift 3 (m - 1) (0 : ℂ) p =
      iteratedDeriv (m - 1) (fun s : ℂ ↦ iteratedDeriv 3 (fun t : ℂ ↦ betaKernel t s) 0) p := by
    rw [betaMixedDerivShift_def,
      betaKernel_iteratedDeriv_comm (by simpa using nonpole_nat_add_one 0) hp_ne 3 (m - 1)]
  have hev : (fun s : ℂ ↦ iteratedDeriv 3 (fun t : ℂ ↦ betaKernel t s) 0) =ᶠ[𝓝 p]
      fun s : ℂ ↦ cubicZetaPsi s * s⁻¹ := by
    filter_upwards [isOpen_forall_ne_neg_nat.mem_nhds hp_ne] with s hs
    rw [iteratedDeriv_three_betaKernel_zero hs, div_eq_mul_inv]
  have hcd_c := contDiffAt_cubicZetaPsi (nonpole_add_one_of_forall_add_nat hp) (m - 1)
  have hcd_inv := contDiffAt_inv hp0 (m - 1)
  have hrhs : ((-1 : ℂ) ^ (0 : ℕ) / 3 * (∑ k ∈ Finset.range (0 + 1), (-1 : ℂ) ^ k /
          (p + (k : ℂ)) ^ m * ((0 : ℕ).choose k : ℂ) *
          (cubicHarmonicCombo 0 - cubicHarmonicCombo (0 - k))) +
        (-1 : ℂ) ^ (m + 0) * ((harmonic 0 : ℂ) ^ 2 + genHarmonicC 0 2) /
          ((m - 1).factorial : ℂ) * betaMixedDerivShift 1 (m - 1) ((0 : ℕ) : ℂ) p -
        (-1 : ℂ) ^ (m + 0) * (harmonic 0 : ℂ) / ((m - 1).factorial : ℂ) *
          betaMixedDerivShift 2 (m - 1) ((0 : ℕ) : ℂ) p +
        (-1 : ℂ) ^ (m + 0) / (3 * ((m - 1).factorial : ℂ)) *
          betaMixedDerivShift 3 (m - 1) ((0 : ℕ) : ℂ) p) =
      -(1 / 3 : ℂ) * ∑ l ∈ Finset.range m,
        (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l)) * iteratedDeriv l cubicZetaPsi p := by
    simp only [Nat.cast_zero, Finset.range_one, Finset.sum_singleton, Nat.zero_sub, sub_self,
      mul_zero, zero_mul, harmonic_zero, Rat.cast_zero, genHarmonicC_zero_left, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div, zero_add]
    rw [hcomm, hev.iteratedDeriv_eq (m - 1), iteratedDeriv_fun_mul hcd_c hcd_inv,
      show (m - 1) + 1 = m by omega, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m - 1 := by have := Finset.mem_range.mp hl; omega
    rw [iteratedDeriv_inv (m - 1 - l) hp0, inv_pow,
      show m - 1 - l + 1 = m - l by omega]
    have hpow_ne : p ^ (m - l) ≠ 0 := pow_ne_zero _ hp0
    have hl_ne : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have hsign_m : (-1 : ℂ) ^ m = -(-1 : ℂ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    calc (-1 : ℂ) ^ m / (3 * ((m - 1).factorial : ℂ)) *
          (((m - 1).choose l : ℂ) * iteratedDeriv l cubicZetaPsi p *
            ((-1 : ℂ) ^ (m - 1 - l) * ((m - 1 - l).factorial : ℂ) * (p ^ (m - l))⁻¹))
        = -(1 / 3 : ℂ) * (((-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1 - l)) *
            (((m - 1).choose l : ℂ) * ((m - 1 - l).factorial : ℂ) /
              ((m - 1).factorial : ℂ)) *
            (p ^ (m - l))⁻¹ * iteratedDeriv l cubicZetaPsi p) := by
          rw [hsign_m]; ring
      _ = -(1 / 3 : ℂ) * ((-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l)) *
            iteratedDeriv l cubicZetaPsi p) := by
          rw [neg_one_pow_mul_neg_one_pow_sub (m - 1) l hlm,
            choose_mul_sub_factorial_div_factorial (m - 1) l hlm]
          field_simp [hl_ne, hpow_ne]
  rw [hrhs] at hthm
  refine hthm.congr_fun fun k ↦ ?_
  simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one]

/-- **Repaired Corollary `\ref{Cor2.12}` (`\eqref{Cor2.12-eq}`)** (`tsum` form). -/
theorem tsum_quadratic_harmonic_diff_div_mul_add_pow {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
        (((k + 1 : ℕ) : ℂ) * (p + ((k + 1 : ℕ) : ℂ)) ^ m)) =
      (-(1 / 3 : ℂ) * ∑ l ∈ Finset.range m,
        (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l)) * iteratedDeriv l cubicZetaPsi p) :=
  (hasSum_quadratic_harmonic_diff_div_mul_add_pow hp hm).tsum_eq

end

end Papers.arxiv_2301_06317
