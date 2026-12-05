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
# Type III Variant Euler Harmonic Sums

Formalizes Theorems `\ref{Theorem2.7}` and `\ref{Theorem2.9}` and Corollaries `\ref{cor2.8}`
and repaired `\ref{Cor2.10}` of Batir and Choi, *Four types of variant Euler harmonic sums*
(`arXiv:2301.06317v1`).

## Main declarations

* `Papers.arxiv_2301_06317.hasSum_typeThree_euler_sum`,
  `Papers.arxiv_2301_06317.tsum_typeThree_euler_sum`: Theorem `\ref{Theorem2.7}`
  (`\eqref{Thm27-eq}`) for all $m, n \in \mathbb{Z}_{\ge 0}$ and $p \in \mathbb{C} \setminus
  \mathbb{Z}_{\le 0}$.
* `Papers.arxiv_2301_06317.hasSum_inv_mul_add_pow`,
  `Papers.arxiv_2301_06317.tsum_inv_mul_add_pow`: Corollary `\ref{cor2.8}` (`\eqref{Cr28-eq}`).
* `Papers.arxiv_2301_06317.hasSum_typeThree_harmonic_euler_sum`,
  `Papers.arxiv_2301_06317.tsum_typeThree_harmonic_euler_sum`: Theorem `\ref{Theorem2.9}`
  (`\eqref{Th29-eq}`).
* `Papers.arxiv_2301_06317.hasSum_harmonic_div_mul_add_pow_quadZetaPsi`,
  `Papers.arxiv_2301_06317.hasSum_harmonic_div_mul_add_pow`,
  `Papers.arxiv_2301_06317.tsum_harmonic_div_mul_add_pow`: repaired Corollary `\ref{Cor2.10}`
  (`\eqref{Cr2-10-eq}`).

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 3, `\ref{Theorem2.7}` (`\eqref{Thm27-eq}`):
    `hasSum_typeThree_euler_sum`, `tsum_typeThree_euler_sum`.
  - Section 3, `\ref{cor2.8}` (`\eqref{Cr28-eq}`):
    `hasSum_inv_mul_add_pow`, `tsum_inv_mul_add_pow`.
  - Section 3, `\ref{Theorem2.9}` (`\eqref{Th29-eq}`):
    `hasSum_typeThree_harmonic_euler_sum`, `tsum_typeThree_harmonic_euler_sum`.
  - Section 3, `\ref{Cor2.10}` (`\eqref{Cr2-10-eq}`):
    `hasSum_harmonic_div_mul_add_pow_quadZetaPsi`, `hasSum_harmonic_div_mul_add_pow`,
    `tsum_harmonic_div_mul_add_pow`.

## Formalization notes

* `\ref{Cor2.10}` (`\eqref{Cr2-10-eq}`, L1044–1055): in `arXiv:2301.06317v1`, the leading
  $\ell = 0$ term on the right-hand side omits the factor $1 / p^{m + 1}$; the exact coefficient is
  $\frac{1}{2 p^{m + 1}} \big\{ (\gamma + \psi(p + 1))^2 + \zeta(2) - \psi'(p + 1) \big\}$.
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

private theorem deriv_betaKernel_zero {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    deriv (fun t : ℂ ↦ betaKernel t s) 0 =
      -((Real.eulerMascheroniConstant : ℂ) + Complex.digamma (s + 1)) * s⁻¹ := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : ∀ m : ℕ, s + 1 ≠ -(m : ℂ) := fun m hm ↦
    hs (m + 1) (by push_cast; linear_combination hm)
  have h01 : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m hm ↦
    nonpole_nat_add_one 0 m (by simpa using hm)
  have h1 : HasDerivAt (fun t : ℂ ↦ Complex.Gamma (t + 1))
      (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have hGd := (Complex.differentiableAt_Gamma 1 h01).hasDerivAt
    have hdg : deriv Complex.Gamma 1 = -(Real.eulerMascheroniConstant : ℂ) := by
      have hdig : Complex.digamma 1 = deriv Complex.Gamma 1 := by
        rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_one, div_one]
      rw [← hdig, Complex.digamma_one]
    have hGd' : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) ((0 : ℂ) + 1) := by
      rwa [zero_add]
    have hc := hGd'.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).add_const (1 : ℂ))
    dsimp [Function.comp_def] at hc
    rw [hdg, mul_one] at hc
    exact hc
  have h2 : HasDerivAt (fun t : ℂ ↦ Complex.Gamma (t + s + 1))
      (Complex.Gamma (s + 1) * Complex.digamma (s + 1)) 0 := by
    have hne : ∀ m : ℕ, (0 : ℂ) + s + 1 ≠ -(m : ℂ) := fun m hm ↦
      hs1 m (by linear_combination hm)
    have hGd := (Complex.differentiableAt_Gamma _ hne).hasDerivAt
    have hGs1_ne : Complex.Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero hs1
    have hdg : deriv Complex.Gamma ((0 : ℂ) + s + 1) =
        Complex.Gamma (s + 1) * Complex.digamma (s + 1) := by
      rw [zero_add, Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hGs1_ne]
    have hlin : HasDerivAt (fun t : ℂ ↦ t + s + 1) 1 0 :=
      ((hasDerivAt_id' (0 : ℂ)).add_const s).add_const (1 : ℂ)
    have hc := hGd.comp (0 : ℂ) hlin
    dsimp [Function.comp_def] at hc
    rwa [mul_one, hdg] at hc
  have hGs1_ne : Complex.Gamma (s + 1) ≠ 0 := Complex.Gamma_ne_zero hs1
  have hGs1_ne' : Complex.Gamma ((0 : ℂ) + s + 1) ≠ 0 := by rwa [zero_add]
  have hdiv := (h1.mul_const (Complex.Gamma s)).fun_div h2 hGs1_ne'
  have heq : (fun t : ℂ ↦ betaKernel t s) =
      fun t : ℂ ↦ Complex.Gamma (t + 1) * Complex.Gamma s / Complex.Gamma (t + s + 1) :=
    funext fun t ↦ betaKernel_def t s
  rw [heq, hdiv.deriv, zero_add, zero_add, Complex.Gamma_one, Complex.Gamma_add_one s hs0]
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  field_simp [hs0, hGs_ne, hGs1_ne]
  ring

private theorem contDiffAt_polygamma_add_one {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (k : ℕ)
    (r : ℕ∞) : ContDiffAt ℂ r (fun s : ℂ ↦ Complex.polygamma k (s + 1)) p := by
  have ha := Complex.analyticAt_polygamma k (nonpole_add_one_of_forall_add_nat hp)
  have hadd : AnalyticAt ℂ (fun s : ℂ ↦ s + 1) p := analyticAt_id.add analyticAt_const
  exact (AnalyticAt.comp (f := fun s : ℂ ↦ s + 1) ha hadd).contDiffAt.of_le le_top

private theorem contDiffAt_digamma_add_one {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (r : ℕ∞) :
    ContDiffAt ℂ r (fun s : ℂ ↦ Complex.digamma (s + 1)) p := by
  simpa [funext Complex.polygamma_zero] using contDiffAt_polygamma_add_one hp 0 r

private theorem contDiffAt_inv {p : ℂ} (hp : p ≠ 0) (r : ℕ∞) :
    ContDiffAt ℂ r (fun s : ℂ ↦ s⁻¹) p :=
  (analyticAt_id.inv hp).contDiffAt.of_le le_top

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

private theorem contDiffAt_quadZetaPsi {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (r : ℕ∞) :
    ContDiffAt ℂ r quadZetaPsi p := by
  have hdig := contDiffAt_digamma_add_one hp r
  have hpg1 := contDiffAt_polygamma_add_one hp 1 r
  have heq : quadZetaPsi = fun s : ℂ ↦
      ((Real.eulerMascheroniConstant : ℂ) + Complex.digamma (s + 1)) ^ 2 +
        riemannZeta 2 - Complex.polygamma 1 (s + 1) := funext quadZetaPsi_def
  rw [heq]
  exact (((contDiffAt_const.add hdig).pow 2).add contDiffAt_const).sub hpg1

private theorem iteratedDeriv_quadZetaPsi {l : ℕ} (hl : 1 ≤ l) {p : ℂ}
    (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) :
    iteratedDeriv l quadZetaPsi p =
      2 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma l (p + 1) -
        Complex.polygamma (l + 1) (p + 1) +
        ∑ j ∈ Finset.range (l + 1),
          (l.choose j : ℂ) * Complex.polygamma j (p + 1) * Complex.polygamma (l - j) (p + 1) := by
  have hdig := contDiffAt_digamma_add_one hp l
  have hpg1 := contDiffAt_polygamma_add_one hp 1 l
  have hconst_zero : ∀ c : ℂ, iteratedDeriv l (fun _ : ℂ ↦ c) p = 0 := fun c ↦ by
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hc1 : ContDiffAt ℂ l (fun s : ℂ ↦ (Real.eulerMascheroniConstant : ℂ) ^ 2 +
      riemannZeta 2 + 2 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma (s + 1)) p :=
    contDiffAt_const.add (contDiffAt_const.mul hdig)
  have hc2 : ContDiffAt ℂ l (fun s : ℂ ↦ Complex.digamma (s + 1) ^ 2) p := hdig.pow 2
  have heq : quadZetaPsi = fun s : ℂ ↦
      ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2 +
          2 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma (s + 1)) +
        Complex.digamma (s + 1) ^ 2 - Complex.polygamma 1 (s + 1) := funext quadZetaPsi_eq
  rw [heq, iteratedDeriv_fun_sub (hc1.add hc2) hpg1, iteratedDeriv_fun_add hc1 hc2,
    iteratedDeriv_fun_add contDiffAt_const (contDiffAt_const.mul hdig), hconst_zero, zero_add,
    iteratedDeriv_const_mul_field]
  have hd_dig : iteratedDeriv l (fun s : ℂ ↦ Complex.digamma (s + 1)) p =
      Complex.polygamma l (p + 1) := by
    simpa [Complex.polygamma_zero] using iteratedDeriv_polygamma_add_one l 0 p
  have hd_pg1 : iteratedDeriv l (fun s : ℂ ↦ Complex.polygamma 1 (s + 1)) p =
      Complex.polygamma (l + 1) (p + 1) :=
    iteratedDeriv_polygamma_add_one l 1 p
  have hd_sq : iteratedDeriv l (fun s : ℂ ↦ Complex.digamma (s + 1) ^ 2) p =
      ∑ j ∈ Finset.range (l + 1),
        (l.choose j : ℂ) * Complex.polygamma j (p + 1) * Complex.polygamma (l - j) (p + 1) := by
    have hsq : (fun s : ℂ ↦ Complex.digamma (s + 1) ^ 2) =
        fun s : ℂ ↦ Complex.digamma (s + 1) * Complex.digamma (s + 1) := funext fun s ↦ sq _
    rw [hsq, iteratedDeriv_fun_mul hdig hdig]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := iteratedDeriv_polygamma_add_one j 0 p
    have h2 := iteratedDeriv_polygamma_add_one (l - j) 0 p
    simp only [add_zero, Complex.polygamma_zero] at h1 h2
    rw [h1, h2]
  rw [hd_dig, hd_pg1, hd_sq]
  ring

/-! ### Theorem `\ref{Theorem2.7}` (`\eqref{Thm27-eq}`) and Corollary `\ref{cor2.8}` -/

/-- **Theorem `\ref{Theorem2.7}` (`\eqref{Thm27-eq}`)** (series form):
for $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ and $m, n \in \mathbb{N}$,
$$\sum_{k=1}^{\infty} \frac{(-1)^n}{k (p + n + k)^{m+1} \binom{n + k}{k}} =
\sum_{k=0}^{n} \frac{(-1)^k}{(p + k)^{m+1}} \binom{n}{k} (H_n - H_{n - k}) -
\frac{(-1)^m}{m!} \frac{\partial}{\partial x} \frac{\partial^m}{\partial s^m}
\left.\frac{\Gamma(x + 1)\Gamma(s)}{\Gamma(x + s + 1)}\right|_{x=n,\,s=p}.$$ -/
theorem hasSum_typeThree_euler_sum {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m n : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ n / (((k + 1 : ℕ) : ℂ) *
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ (m + 1) * ((n + k + 1).choose (k + 1) : ℂ)))
      ((∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
          (n.choose k : ℂ) * ((harmonic n : ℂ) - (harmonic (n - k) : ℂ))) -
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p) := by
  have hx_re : -(m + 1 : ℝ) < ((n : ℂ)).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have h1 := hasSum_iteratedDeriv_betaKernel_binom_series (x := (n : ℂ)) (p := p) 1 m
    hx_re (nonpole_nat_add_one n) hp
  simp only [iteratedDeriv_one] at h1
  have hsplit := ((hasSum_nat_add_iff' (n + 1)).mpr h1).neg
  have hhead : (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        (n.choose k : ℂ) * ((harmonic n : ℂ) - (harmonic (n - k) : ℂ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [deriv_gammaChoose_nat_head (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring
  rw [hhead] at hsplit
  have hlimit : -((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p -
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        (n.choose k : ℂ) * ((harmonic n : ℂ) - (harmonic (n - k) : ℂ))) =
      (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
          (n.choose k : ℂ) * ((harmonic n : ℂ) - (harmonic (n - k) : ℂ))) -
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p := by ring
  rw [hlimit] at hsplit
  refine hsplit.congr_fun fun k ↦ ?_
  have hidx : k + (n + 1) = n + 1 + k := by omega
  have hidx' : k + (n + 1) = n + k + 1 := by omega
  have hkk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign : -((-1 : ℂ) ^ (n + k + 1) * (-1 : ℂ) ^ k) = (-1 : ℂ) ^ n := by
    rw [show n + k + 1 = (n + 1) + k by omega, pow_add, mul_assoc, hkk, mul_one, pow_succ]
    ring
  have hne1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hne2 : (p + ((n + k + 1 : ℕ) : ℂ)) ^ (m + 1) ≠ 0 :=
    pow_ne_zero (m + 1) (hp (n + k + 1))
  have hne3 : ((n + k + 1).choose (k + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hidx, deriv_gammaChoose_nat_tail n k, ← hidx, hidx']
  simp only [show n + (k + 1) = n + k + 1 by omega]
  rw [← hsign]
  field_simp [hne1, hne2, hne3]

/-- **Theorem `\ref{Theorem2.7}` (`\eqref{Thm27-eq}`)** (`tsum` form). -/
theorem tsum_typeThree_euler_sum {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m n : ℕ) :
    (∑' k : ℕ, (-1 : ℂ) ^ n / (((k + 1 : ℕ) : ℂ) *
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ (m + 1) * ((n + k + 1).choose (k + 1) : ℂ))) =
      ((∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
          (n.choose k : ℂ) * ((harmonic n : ℂ) - (harmonic (n - k) : ℂ))) -
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p) :=
  (hasSum_typeThree_euler_sum hp m n).tsum_eq

/-- **Corollary `\ref{cor2.8}` (`\eqref{Cr28-eq}`)** (series form):
for $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ and $m \in \mathbb{N}$,
$$\sum_{k=1}^{\infty} \frac{1}{k(p + k)^{m + 1}} =
\frac{\gamma}{p^{m + 1}} + \frac{1}{p^{m + 1}} \sum_{j=0}^{m} \frac{(-1)^j p^j}{j!}
\psi^{(j)}(p + 1).$$ -/
theorem hasSum_inv_mul_add_pow {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (1 : ℂ) / (((k + 1 : ℕ) : ℂ) * (p + ((k + 1 : ℕ) : ℂ)) ^ (m + 1)))
      ((Real.eulerMascheroniConstant : ℂ) / p ^ (m + 1) +
        1 / p ^ (m + 1) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * p ^ j / (j.factorial : ℂ) * Complex.polygamma j (p + 1)) := by
  have hthm := hasSum_typeThree_euler_sum hp m 0
  simp only [Nat.cast_zero, pow_zero, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
    Finset.range_one, Finset.sum_singleton, Nat.zero_sub, sub_self, mul_zero, zero_sub] at hthm
  have hp0 : p ≠ 0 := by simpa using hp 0
  have hp_ne : ∀ k : ℕ, p ≠ -(k : ℂ) := nonpole_of_forall_add_nat hp
  have hcomm : betaMixedDerivShift 1 m (0 : ℂ) p =
      iteratedDeriv m (fun s : ℂ ↦ deriv (fun t : ℂ ↦ betaKernel t s) 0) p := by
    rw [betaMixedDerivShift_def,
      betaKernel_iteratedDeriv_comm (by simpa using nonpole_nat_add_one 0) hp_ne 1 m]
    congr 1
    ext s
    rw [iteratedDeriv_one]
  have hev : (fun s : ℂ ↦ deriv (fun t : ℂ ↦ betaKernel t s) 0) =ᶠ[𝓝 p]
      fun s : ℂ ↦ -((Real.eulerMascheroniConstant : ℂ) * s⁻¹ +
        Complex.digamma (s + 1) * s⁻¹) := by
    filter_upwards [isOpen_forall_ne_neg_nat.mem_nhds hp_ne] with s hs
    rw [deriv_betaKernel_zero hs]
    ring
  have hcd_inv := contDiffAt_inv hp0 m
  have hcd_dig := contDiffAt_digamma_add_one hp m
  have hder : -((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDerivShift 1 m (0 : ℂ) p) =
      (Real.eulerMascheroniConstant : ℂ) / p ^ (m + 1) +
        1 / p ^ (m + 1) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * p ^ j / (j.factorial : ℂ) * Complex.polygamma j (p + 1) := by
    rw [hcomm, hev.iteratedDeriv_eq m, iteratedDeriv_fun_neg,
      iteratedDeriv_fun_add (contDiffAt_const.mul hcd_inv) (hcd_dig.mul hcd_inv),
      iteratedDeriv_const_mul_field, iteratedDeriv_inv m hp0,
      iteratedDeriv_fun_mul hcd_dig hcd_inv]
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hp_pow : p ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hp0
    have hsign_m : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hterm1 : (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        ((Real.eulerMascheroniConstant : ℂ) *
          ((-1 : ℂ) ^ m * (m.factorial : ℂ) * p⁻¹ ^ (m + 1))) =
        (Real.eulerMascheroniConstant : ℂ) / p ^ (m + 1) := by
      rw [inv_pow]
      field_simp [hm_ne, hp_pow]
      linear_combination (Real.eulerMascheroniConstant : ℂ) * hsign_m
    have hterm2 : (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
          iteratedDeriv j (fun s : ℂ ↦ Complex.digamma (s + 1)) p *
          iteratedDeriv (m - j) (fun s : ℂ ↦ s⁻¹) p =
        1 / p ^ (m + 1) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * p ^ j / (j.factorial : ℂ) * Complex.polygamma j (p + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdg_j := iteratedDeriv_polygamma_add_one j 0 p
      simp only [add_zero, Complex.polygamma_zero] at hdg_j
      rw [hdg_j, iteratedDeriv_inv (m - j) hp0, inv_pow,
        show m - j + 1 = m + 1 - j by omega]
      have hpow_split : p ^ (m + 1) = p ^ j * p ^ (m + 1 - j) := by
        rw [← pow_add, show j + (m + 1 - j) = m + 1 by omega]
      have hpow_ne' : p ^ (m + 1 - j) ≠ 0 := pow_ne_zero _ hp0
      have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      calc (-1 : ℂ) ^ m / (m.factorial : ℂ) *
            ((m.choose j : ℂ) * Complex.polygamma j (p + 1) *
              ((-1 : ℂ) ^ (m - j) * ((m - j).factorial : ℂ) * (p ^ (m + 1 - j))⁻¹))
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j)) *
              ((m.choose j : ℂ) * ((m - j).factorial : ℂ) / (m.factorial : ℂ)) *
              (p ^ (m + 1 - j))⁻¹ * Complex.polygamma j (p + 1) := by ring
        _ = (-1 : ℂ) ^ j * (j.factorial : ℂ)⁻¹ * (p ^ (m + 1 - j))⁻¹ *
              Complex.polygamma j (p + 1) := by
            rw [neg_one_pow_mul_neg_one_pow_sub m j hjm,
              choose_mul_sub_factorial_div_factorial m j hjm]
        _ = 1 / p ^ (m + 1) * ((-1 : ℂ) ^ j * p ^ j / (j.factorial : ℂ) *
              Complex.polygamma j (p + 1)) := by
            rw [hpow_split]
            field_simp [hp0, hj_ne, hpow_ne']
    calc -((-1 : ℂ) ^ m / (m.factorial : ℂ) *
          -(((Real.eulerMascheroniConstant : ℂ) *
              ((-1 : ℂ) ^ m * (m.factorial : ℂ) * p⁻¹ ^ (m + 1))) +
            ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
              iteratedDeriv j (fun s : ℂ ↦ Complex.digamma (s + 1)) p *
              iteratedDeriv (m - j) (fun s : ℂ ↦ s⁻¹) p))
        = (-1 : ℂ) ^ m / (m.factorial : ℂ) *
            ((Real.eulerMascheroniConstant : ℂ) *
              ((-1 : ℂ) ^ m * (m.factorial : ℂ) * p⁻¹ ^ (m + 1))) +
          (-1 : ℂ) ^ m / (m.factorial : ℂ) *
            ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
              iteratedDeriv j (fun s : ℂ ↦ Complex.digamma (s + 1)) p *
              iteratedDeriv (m - j) (fun s : ℂ ↦ s⁻¹) p := by ring
      _ = (Real.eulerMascheroniConstant : ℂ) / p ^ (m + 1) +
            1 / p ^ (m + 1) * ∑ j ∈ Finset.range (m + 1),
              (-1 : ℂ) ^ j * p ^ j / (j.factorial : ℂ) * Complex.polygamma j (p + 1) := by
          rw [hterm1, hterm2]
  rwa [hder] at hthm

/-- **Corollary `\ref{cor2.8}` (`\eqref{Cr28-eq}`)** (`tsum` form). -/
theorem tsum_inv_mul_add_pow {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m : ℕ) :
    (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) * (p + ((k + 1 : ℕ) : ℂ)) ^ (m + 1))) =
      ((Real.eulerMascheroniConstant : ℂ) / p ^ (m + 1) +
        1 / p ^ (m + 1) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * p ^ j / (j.factorial : ℂ) * Complex.polygamma j (p + 1)) :=
  (hasSum_inv_mul_add_pow hp m).tsum_eq

/-! ### Theorem `\ref{Theorem2.9}` (`\eqref{Th29-eq}`) and Repaired Corollary `\ref{Cor2.10}` -/

/-- **Theorem `\ref{Theorem2.9}` (`\eqref{Th29-eq}`)** (series form):
for $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ and $m, n \in \mathbb{N}$,
$$\sum_{k=1}^{\infty} \frac{(-1)^n H_{k - 1}}{k (p + n + k)^{m + 1} \binom{n + k}{k}} =
\frac{1}{2} \sum_{k=0}^{n} \frac{(-1)^k}{(p + k)^{m + 1}} \binom{n}{k}
\big(H_n^2 + H_n^{(2)} - H_{n - k}^2 - H_{n - k}^{(2)}\big) +
\frac{(-1)^m}{2\,m!} \left(\frac{\partial^2}{\partial x^2} - 2 H_n \frac{\partial}{\partial x}
\right) \frac{\partial^m}{\partial s^m}\frac{\Gamma(x + 1)\Gamma(s)}{\Gamma(x + s + 1)}
\bigg|_{x=n,\,s=p}.$$ -/
theorem hasSum_typeThree_harmonic_euler_sum {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m n : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ n * (harmonic k : ℂ) / (((k + 1 : ℕ) : ℂ) *
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ (m + 1) * ((n + k + 1).choose (k + 1) : ℂ)))
      (1 / 2 * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
          (n.choose k : ℂ) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2 -
            (harmonic (n - k) : ℂ) ^ 2 - genHarmonicC (n - k) 2)) +
        (-1 : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
          (betaMixedDerivShift 2 m (n : ℂ) p -
            2 * (harmonic n : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p)) := by
  have hx_re : -(m + 1 : ℝ) < ((n : ℂ)).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have h2 := hasSum_iteratedDeriv_betaKernel_binom_series (x := (n : ℂ)) (p := p) 2 m
    hx_re (nonpole_nat_add_one n) hp
  have h1 := hasSum_iteratedDeriv_betaKernel_binom_series (x := (n : ℂ)) (p := p) 1 m
    hx_re (nonpole_nat_add_one n) hp
  simp only [iteratedDeriv_one] at h1
  have hL2 := h2.sub (h1.mul_left (2 * (harmonic n : ℂ)))
  have hL2_congr : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        (iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) -
          2 * (harmonic n : ℂ) * deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ)))
      ((-1 : ℂ) ^ m / (m.factorial : ℂ) *
        (betaMixedDerivShift 2 m (n : ℂ) p -
          2 * (harmonic n : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p)) := by
    convert hL2 using 1
    · ext k; ring
    · ring
  have hsplit := ((hasSum_nat_add_iff' (n + 1)).mpr hL2_congr).mul_left (1 / 2 : ℂ)
  have hhead : (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        (iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ) -
          2 * (harmonic n : ℂ) * deriv (fun t : ℂ ↦ Complex.gammaChoose t (k : ℂ)) (n : ℂ))) =
      -(∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
        (n.choose k : ℂ) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2 -
          (harmonic (n - k) : ℂ) ^ 2 - genHarmonicC (n - k) 2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [L2_gammaChoose_nat_head (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring
  rw [hhead] at hsplit
  have hrhs : (1 / 2 : ℂ) * ((-1 : ℂ) ^ m / (m.factorial : ℂ) *
        (betaMixedDerivShift 2 m (n : ℂ) p -
          2 * (harmonic n : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p) -
        -(∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
          (n.choose k : ℂ) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2 -
            (harmonic (n - k) : ℂ) ^ 2 - genHarmonicC (n - k) 2))) =
      1 / 2 * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
          (n.choose k : ℂ) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2 -
            (harmonic (n - k) : ℂ) ^ 2 - genHarmonicC (n - k) 2)) +
        (-1 : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
          (betaMixedDerivShift 2 m (n : ℂ) p -
            2 * (harmonic n : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p) := by ring
  rw [hrhs] at hsplit
  refine hsplit.congr_fun fun k ↦ ?_
  have hidx : k + (n + 1) = n + 1 + k := by omega
  have hidx' : k + (n + 1) = n + k + 1 := by omega
  have hkk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign : -((-1 : ℂ) ^ (n + k + 1) * (-1 : ℂ) ^ k) = (-1 : ℂ) ^ n := by
    rw [show n + k + 1 = (n + 1) + k by omega, pow_add, mul_assoc, hkk, mul_one, pow_succ]
    ring
  have hne1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hne2 : (p + ((n + k + 1 : ℕ) : ℂ)) ^ (m + 1) ≠ 0 :=
    pow_ne_zero (m + 1) (hp (n + k + 1))
  have hne3 : ((n + k + 1).choose (k + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hidx, L2_gammaChoose_nat_tail n k, ← hidx, hidx']
  simp only [show n + (k + 1) = n + k + 1 by omega]
  rw [← hsign]
  field_simp [hne1, hne2, hne3]

/-- **Theorem `\ref{Theorem2.9}` (`\eqref{Th29-eq}`)** (`tsum` form). -/
theorem tsum_typeThree_harmonic_euler_sum {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m n : ℕ) :
    (∑' k : ℕ, (-1 : ℂ) ^ n * (harmonic k : ℂ) / (((k + 1 : ℕ) : ℂ) *
        (p + ((n + k + 1 : ℕ) : ℂ)) ^ (m + 1) * ((n + k + 1).choose (k + 1) : ℂ))) =
      (1 / 2 * (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (p + (k : ℂ)) ^ (m + 1) *
          (n.choose k : ℂ) * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2 -
            (harmonic (n - k) : ℂ) ^ 2 - genHarmonicC (n - k) 2)) +
        (-1 : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
          (betaMixedDerivShift 2 m (n : ℂ) p -
            2 * (harmonic n : ℂ) * betaMixedDerivShift 1 m (n : ℂ) p)) :=
  (hasSum_typeThree_harmonic_euler_sum hp m n).tsum_eq

/-- **Repaired Corollary `\ref{Cor2.10}` (in terms of `quadZetaPsi`)**:
for $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ and $m \in \mathbb{N}$,
$$\sum_{k=1}^{\infty} \frac{H_{k - 1}}{k (p + k)^{m + 1}} =
\frac{1}{2} \sum_{\ell=0}^{m} \frac{(-1)^\ell}{\ell!\,p^{m - \ell + 1}} h^{(\ell)}(p),$$
where $h(z) = (\gamma + \psi(z + 1))^2 + \zeta(2) - \psi'(z + 1)$ (`quadZetaPsi`). -/
theorem hasSum_harmonic_div_mul_add_pow_quadZetaPsi {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (m : ℕ) :
    HasSum (fun k : ℕ ↦ (harmonic k : ℂ) / (((k + 1 : ℕ) : ℂ) *
        (p + ((k + 1 : ℕ) : ℂ)) ^ (m + 1)))
      (1 / 2 * ∑ l ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
          iteratedDeriv l quadZetaPsi p) := by
  have hthm := hasSum_typeThree_harmonic_euler_sum hp m 0
  simp only [Nat.cast_zero, pow_zero, one_mul, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
    Finset.range_one, Finset.sum_singleton, Nat.zero_sub, harmonic_zero, Rat.cast_zero,
    genHarmonicC_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_self, mul_zero, zero_mul, sub_zero] at hthm
  have hp0 : p ≠ 0 := by simpa using hp 0
  have hp_ne : ∀ k : ℕ, p ≠ -(k : ℂ) := nonpole_of_forall_add_nat hp
  have hcomm : betaMixedDerivShift 2 m (0 : ℂ) p =
      iteratedDeriv m (fun s : ℂ ↦ iteratedDeriv 2 (fun t : ℂ ↦ betaKernel t s) 0) p := by
    rw [betaMixedDerivShift_def,
      betaKernel_iteratedDeriv_comm (by simpa using nonpole_nat_add_one 0) hp_ne 2 m]
  have hev : (fun s : ℂ ↦ iteratedDeriv 2 (fun t : ℂ ↦ betaKernel t s) 0) =ᶠ[𝓝 p]
      fun s : ℂ ↦ quadZetaPsi s * s⁻¹ := by
    filter_upwards [isOpen_forall_ne_neg_nat.mem_nhds hp_ne] with s hs
    rw [iteratedDeriv_two_betaKernel_zero hs, div_eq_mul_inv]
  have hcd_q := contDiffAt_quadZetaPsi hp m
  have hcd_inv := contDiffAt_inv hp0 m
  have hrhs : (-1 : ℂ) ^ m / (2 * (m.factorial : ℂ)) * betaMixedDerivShift 2 m (0 : ℂ) p =
      1 / 2 * ∑ l ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
          iteratedDeriv l quadZetaPsi p := by
    rw [hcomm, hev.iteratedDeriv_eq m,
      iteratedDeriv_fun_mul hcd_q hcd_inv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [iteratedDeriv_inv (m - l) hp0, inv_pow, show m - l + 1 = m - l + 1 by rfl]
    have hpow_ne : p ^ (m - l + 1) ≠ 0 := pow_ne_zero _ hp0
    have hl_ne : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    calc (-1 : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
          ((m.choose l : ℂ) * iteratedDeriv l quadZetaPsi p *
            ((-1 : ℂ) ^ (m - l) * ((m - l).factorial : ℂ) * (p ^ (m - l + 1))⁻¹))
        = 1 / 2 * (((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - l)) *
            ((m.choose l : ℂ) * ((m - l).factorial : ℂ) / (m.factorial : ℂ)) *
            (p ^ (m - l + 1))⁻¹ * iteratedDeriv l quadZetaPsi p) := by ring
      _ = 1 / 2 * ((-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
            iteratedDeriv l quadZetaPsi p) := by
          rw [neg_one_pow_mul_neg_one_pow_sub m l hlm,
            choose_mul_sub_factorial_div_factorial m l hlm]
          field_simp [hl_ne, hpow_ne]
  rwa [hrhs] at hthm

/-- **Repaired Corollary `\ref{Cor2.10}` (`\eqref{Cr2-10-eq}`)** (series form):
for $p \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ and $m \in \mathbb{N}$,
$$\sum_{k=1}^{\infty} \frac{H_{k - 1}}{k (p + k)^{m + 1}} =
\frac{1}{2 p^{m + 1}} \Big\{ (\gamma + \psi(p + 1))^2 + \zeta(2) - \psi'(p + 1) \Big\} +
\frac{1}{2} \sum_{\ell=1}^{m} \frac{(-1)^\ell}{\ell!\,p^{m - \ell + 1}}
\Big\{ 2\gamma\,\psi^{(\ell)}(p + 1) - \psi^{(\ell + 1)}(p + 1) +
\sum_{j=0}^{\ell} \binom{\ell}{j} \psi^{(j)}(p + 1)\psi^{(\ell - j)}(p + 1) \Big\}.$$
(Repairs the omitted $1 / p^{m + 1}$ factor on the leading $\ell = 0$ term in
`arXiv:2301.06317v1`.) -/
theorem hasSum_harmonic_div_mul_add_pow {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m : ℕ) :
    HasSum (fun k : ℕ ↦ (harmonic k : ℂ) / (((k + 1 : ℕ) : ℂ) *
        (p + ((k + 1 : ℕ) : ℂ)) ^ (m + 1)))
      (1 / (2 * p ^ (m + 1)) * (((Real.eulerMascheroniConstant : ℂ) +
          Complex.digamma (p + 1)) ^ 2 + riemannZeta 2 - Complex.polygamma 1 (p + 1)) +
        1 / 2 * ∑ l ∈ Finset.Icc 1 m,
          (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
            (2 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma l (p + 1) -
              Complex.polygamma (l + 1) (p + 1) +
              ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) *
                Complex.polygamma j (p + 1) * Complex.polygamma (l - j) (p + 1))) := by
  have hq := hasSum_harmonic_div_mul_add_pow_quadZetaPsi hp m
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m :=
    Finset.ext fun x ↦ by simp
  have hsplit : (∑ l ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
          iteratedDeriv l quadZetaPsi p) =
      (-1 : ℂ) ^ 0 / ((Nat.factorial 0 : ℂ) * p ^ (m - 0 + 1)) *
          iteratedDeriv 0 quadZetaPsi p +
        ∑ l ∈ Finset.Icc 1 m, (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
          iteratedDeriv l quadZetaPsi p := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), hIco]
  have h0 : 1 / 2 * ((-1 : ℂ) ^ 0 / ((Nat.factorial 0 : ℂ) * p ^ (m - 0 + 1)) *
        iteratedDeriv 0 quadZetaPsi p) =
      1 / (2 * p ^ (m + 1)) * (((Real.eulerMascheroniConstant : ℂ) +
        Complex.digamma (p + 1)) ^ 2 + riemannZeta 2 - Complex.polygamma 1 (p + 1)) := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.sub_zero, one_mul,
      iteratedDeriv_zero, quadZetaPsi_def]
    ring
  have htail : (∑ l ∈ Finset.Icc 1 m, (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
        iteratedDeriv l quadZetaPsi p) =
      ∑ l ∈ Finset.Icc 1 m, (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
        (2 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma l (p + 1) -
          Complex.polygamma (l + 1) (p + 1) +
          ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) *
            Complex.polygamma j (p + 1) * Complex.polygamma (l - j) (p + 1)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [iteratedDeriv_quadZetaPsi (Finset.mem_Icc.mp hl).1 hp]
  rw [hsplit, mul_add, h0, htail] at hq
  exact hq

/-- **Repaired Corollary `\ref{Cor2.10}` (`\eqref{Cr2-10-eq}`)** (`tsum` form). -/
theorem tsum_harmonic_div_mul_add_pow {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0) (m : ℕ) :
    (∑' k : ℕ, (harmonic k : ℂ) / (((k + 1 : ℕ) : ℂ) *
        (p + ((k + 1 : ℕ) : ℂ)) ^ (m + 1))) =
      (1 / (2 * p ^ (m + 1)) * (((Real.eulerMascheroniConstant : ℂ) +
          Complex.digamma (p + 1)) ^ 2 + riemannZeta 2 - Complex.polygamma 1 (p + 1)) +
        1 / 2 * ∑ l ∈ Finset.Icc 1 m,
          (-1 : ℂ) ^ l / ((l.factorial : ℂ) * p ^ (m - l + 1)) *
            (2 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma l (p + 1) -
              Complex.polygamma (l + 1) (p + 1) +
              ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) *
                Complex.polygamma j (p + 1) * Complex.polygamma (l - j) (p + 1))) :=
  (hasSum_harmonic_div_mul_add_pow hp m).tsum_eq

end

end Papers.arxiv_2301_06317
