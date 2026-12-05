module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
public import Papers.arxiv_2308_05682.ConnectedSlit
public import Papers.arxiv_2308_05682.ConnectedSlitCartan
import Papers.arxiv_2308_05682.ConnectedSlitInversion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Higher-Order Slit Derivatives, `λ₁`-Integration by Parts, and Radial Regularity

Higher-order $\lambda_1$-differentiation of the Fourier-inverted `phiKernel` slit jump,
$(l - 1)$-fold $\lambda_1$-integration by parts on $[a, b] \subset (1, \infty)$, and
$C^2((1, \infty))$ parametric regularity of the connected radial integral in Section 2.2
of Yan V. Fyodorov (`arXiv:2308.05682v1`).

## Main declarations

- `iteratedDeriv_fourier_inversion_phiKernel_slit_jump`: $\lambda_1$-differentiation of the
  distributional slit jump and $k$-Fourier inversion of `phiKernel`, recovering
  $\frac{1}{4\pi}\partial_{\lambda_1}^n S_{\psi,\chi}(\gamma; \lambda_1)$ for $\lambda_1 > 1$.
- `intervalIntegral_mul_iteratedDeriv_eq_of_eq_zero_nhds`: $n$-fold integration by parts on
  $[a, b] \subset (1, \infty)$ when the Cartan slice vanishes in neighborhoods of $a$ and $b$.
- `continuousOn_iteratedDeriv_div_sq`: joint continuity of
  $\partial_x^k (F(\lambda, x) / (x - \lambda)^2)$ on $[-1, 1] \times (1, \infty)$.
- `contDiffOn_connected_radial_Ioi`: $C^2$ regularity on $(1, \infty)$ of the connected
  radial integral
  $\int_{-1}^1 (x - \lambda)^M \partial_x^{M-1}(F(\lambda, x)/(x - \lambda)^2)\,d\lambda$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 283–348, Eqs. `\ref{slitphiB}`, `\ref{corrGperf22}`, `\ref{denKcontA}`,
  `\ref{denKcontB}`, and `\ref{denKcontFINA}`).

## Formalization notes

- Incorporates the $-i$ prefactor in Eq. `\ref{slitphiB}` and the $(2\pi)^{-1}$ Fourier
  normalization from line 177.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Interval

/-! ### 1. Differentiability of Real Casts and `phiKernel` Slit-Inversion Slices -/

/-- Higher-order `iteratedDeriv` preserves `ContDiffOn` on `(1, ∞)`. -/
lemma contDiffOn_iteratedDeriv_Ioi {k m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) f (Set.Ioi 1)) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) (Set.Ioi 1) := by
  induction k generalizing m f with
  | zero => simpa using hf
  | succ k ih =>
    have hf1 : ContDiffOn ℝ (((1 + (k + m) : ℕ) : WithTop ℕ∞)) f (Set.Ioi 1) := by
      simpa only [show 1 + (k + m) = k + 1 + m by omega] using hf
    have hf' : ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) (derivWithin f (Set.Ioi 1)) (Set.Ioi 1) :=
      hf1.derivWithin (uniqueDiffOn_Ioi 1) (by norm_cast; omega)
    have hcongr : ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) (deriv f) (Set.Ioi 1) :=
      hf'.congr fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
    simpa only [iteratedDeriv_succ'] using ih hcongr

private lemma iteratedDeriv_ofReal_Ioi {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f (Set.Ioi 1)) {x : ℝ} (hx : 1 < x) :
    iteratedDeriv n (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    have hf1 : ContDiffOn ℝ (((1 + n : ℕ) : WithTop ℕ∞)) f (Set.Ioi 1) := by
      simpa only [Nat.add_comm 1 n] using hf
    have hf' : ContDiffOn ℝ (n : WithTop ℕ∞) (derivWithin f (Set.Ioi 1)) (Set.Ioi 1) :=
      hf1.derivWithin (uniqueDiffOn_Ioi 1) (by norm_cast; omega)
    have hderiv_cd : ContDiffOn ℝ (n : WithTop ℕ∞) (deriv f) (Set.Ioi 1) :=
      hf'.congr fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
    have hdiff_on : DifferentiableOn ℝ f (Set.Ioi 1) :=
      hf1.differentiableOn (by norm_cast; omega)
    have hev : (deriv fun t : ℝ ↦ (f t : ℂ)) =ᶠ[nhds x] fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      have hdt : HasDerivAt f (deriv f t) t :=
        (hdiff_on.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
      exact (hdt.ofReal_comp).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hev.iteratedDeriv_eq]
    exact ih hderiv_cd hx

/-- Higher-order $\lambda_1$-differentiation of the distributional slit jump and $k$-Fourier
inversion of `phiKernel` for $\lambda_1 > 1$, recovering
$\frac{1}{4\pi}\partial_{\lambda_1}^n S_{\psi,\chi}(\gamma; \lambda_1)$. -/
theorem iteratedDeriv_fourier_inversion_phiKernel_slit_jump (γ lam1 : ℝ) (hγ : 0 < γ)
    (hlam1 : 1 < lam1) (n : ℕ) {ψ χ : ℝ → ℝ}
    (hψ_cont : ContDiff ℝ ((max 4 (n + 2) : ℕ) : WithTop ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hχ_cont : ContDiff ℝ ((max 2 (n + 2) : ℕ) : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Set.Ioi 0) :
    iteratedDeriv n (fun t : ℝ ↦
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel γ t k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ t k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (χ v : ℂ))) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (ψ r : ℂ)) lam1 =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * ((iteratedDeriv n (cartanSlitSlice γ ψ χ) lam1 : ℝ) : ℂ) := by
  have hψ4 : ContDiff ℝ 4 ψ := hψ_cont.of_le (by exact_mod_cast le_max_left 4 (n + 2))
  have hχ2 : ContDiff ℝ 2 χ := hχ_cont.of_le (by exact_mod_cast le_max_left 2 (n + 2))
  have hψn : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) ψ :=
    hψ_cont.of_le (by exact_mod_cast le_max_right 4 (n + 2))
  have hχn : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞) χ :=
    hχ_cont.of_le (by exact_mod_cast le_max_right 2 (n + 2))
  have hev : (fun t : ℝ ↦
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel γ t k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ t k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (χ v : ℂ))) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (ψ r : ℂ)) =ᶠ[nhds lam1]
      fun t : ℝ ↦ ((1 / (4 * Real.pi) : ℝ) : ℂ) * (cartanSlitSlice γ ψ χ t : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam1] with t ht
    rw [fourier_inversion_phiKernel_slit_jump γ t hγ ht hψ4 hψ_supp hχ2 hχ_supp hχ_pos,
      cartanSlitSlice_def]
    congr 1
    simp_rw [← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  have hcd_S : ContDiffOn ℝ (n : WithTop ℕ∞) (cartanSlitSlice γ ψ χ) (Set.Ioi 1) := by
    exact_mod_cast contDiffOn_cartanSlitSlice (m := n) hγ hψn hχn
  have hcd_SC : ContDiffAt ℝ (n : WithTop ℕ∞) (fun t : ℝ ↦ (cartanSlitSlice γ ψ χ t : ℂ)) lam1 :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hcd_S).contDiffAt (isOpen_Ioi.mem_nhds hlam1)
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul _ hcd_SC, iteratedDeriv_ofReal_Ioi hcd_S hlam1]

/-! ### 2. Higher-Order `λ₁`-Integration by Parts and OPF Regularity -/

/-- $n$-fold integration by parts on $[a, b] \subset (1, \infty)$ when $S$ vanishes in
neighborhoods of both endpoints $a$ and $b$. -/
lemma intervalIntegral_mul_iteratedDeriv_eq_of_eq_zero_nhds {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∀ (n : ℕ) {g S : ℝ → ℝ},
      ContDiffOn ℝ (n : WithTop ℕ∞) g (Set.Ioi 1) →
      ContDiffOn ℝ (n : WithTop ℕ∞) S (Set.Ioi 1) →
      (S =ᶠ[nhds a] 0) →
      (S =ᶠ[nhds b] 0) →
      (∫ t in a..b, g t * iteratedDeriv n S t) =
        (-1 : ℝ) ^ n * ∫ t in a..b, iteratedDeriv n g t * S t
  | 0, g, S, _, _, _, _ => by simp
  | n + 1, g, S, hg, hS, hSa, hSb => by
    have hsub : Set.uIcc a b ⊆ Set.Ioi (1 : ℝ) := by
      rw [Set.uIcc_of_le hab]
      exact fun t ht ↦ lt_of_lt_of_le ha ht.1
    have hg1 : ContDiffOn ℝ (((1 + n : ℕ) : WithTop ℕ∞)) g (Set.Ioi 1) := by
      simpa only [Nat.add_comm 1 n] using hg
    have hg_deriv : ContDiffOn ℝ (n : WithTop ℕ∞) (deriv g) (Set.Ioi 1) :=
      (hg1.derivWithin (uniqueDiffOn_Ioi 1) (by norm_cast; omega)).congr fun t ht ↦
        (derivWithin_of_isOpen isOpen_Ioi ht).symm
    have hSn_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) (iteratedDeriv n S) (Set.Ioi 1) :=
      contDiffOn_iteratedDeriv_Ioi (k := n) (m := 1) hS
    have hSn_diff : DifferentiableOn ℝ (iteratedDeriv n S) (Set.Ioi 1) :=
      hSn_cd.differentiableOn one_ne_zero
    have hg_diff : DifferentiableOn ℝ g (Set.Ioi 1) :=
      hg1.differentiableOn (by norm_cast; omega)
    have hSn1_cont : ContinuousOn (iteratedDeriv (n + 1) S) (Set.Ioi 1) :=
      (contDiffOn_iteratedDeriv_Ioi (k := n + 1) (m := 0) (by simpa using hS)).continuousOn
    have hSn1_cont' : ContinuousOn (deriv (iteratedDeriv n S)) (Set.Ioi 1) :=
      hSn1_cont.congr fun t _ ↦ congrFun iteratedDeriv_succ.symm t
    have hg_dcont : ContinuousOn (deriv g) (Set.Ioi 1) :=
      (hg_deriv.of_le zero_le).continuousOn
    have hSna : iteratedDeriv n S a = 0 := by rw [hSa.iteratedDeriv_eq n]; simp
    have hSnb : iteratedDeriv n S b = 0 := by rw [hSb.iteratedDeriv_eq n]; simp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht ↦ (hg_diff.differentiableAt (isOpen_Ioi.mem_nhds (hsub ht))).hasDerivAt)
      (fun t ht ↦ (hSn_diff.differentiableAt (isOpen_Ioi.mem_nhds (hsub ht))).hasDerivAt)
      ((hg_dcont.mono hsub).intervalIntegrable)
      ((hSn1_cont'.mono hsub).intervalIntegrable)
    have hfn_S : (fun t ↦ g t * iteratedDeriv (n + 1) S t) =
        fun t ↦ g t * deriv (iteratedDeriv n S) t :=
      funext fun t ↦ by rw [iteratedDeriv_succ]
    have hibp' : (∫ t in a..b, g t * iteratedDeriv (n + 1) S t) =
        -∫ t in a..b, deriv g t * iteratedDeriv n S t := by
      rw [hfn_S, hibp, hSnb, hSna, mul_zero, mul_zero, sub_self, zero_sub]
    have hIH := intervalIntegral_mul_iteratedDeriv_eq_of_eq_zero_nhds ha hab n
      hg_deriv (hS.of_le (by exact_mod_cast Nat.le_succ n)) hSa hSb
    rw [hibp', hIH]
    simp only [iteratedDeriv_succ'] at *
    rw [pow_succ']
    ring

private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iteratedDeriv_sub_inv_sq_real (lam : ℝ) :
    ∀ (m : ℕ) {x : ℝ}, x - lam ≠ 0 →
      iteratedDeriv m (fun t : ℝ ↦ (t - lam)⁻¹ ^ 2) x =
        (-1 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ) * (x - lam)⁻¹ ^ (2 + m)
  | 0, x, _ => by simp
  | m + 1, x, hx => by
    have hopen : IsOpen {t : ℝ | t - lam ≠ 0} :=
      isOpen_ne.preimage (continuous_id.sub continuous_const)
    have hev : iteratedDeriv m (fun t : ℝ ↦ (t - lam)⁻¹ ^ 2) =ᶠ[nhds x]
        fun t : ℝ ↦ (-1 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ) * (t - lam)⁻¹ ^ (2 + m) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact iteratedDeriv_sub_inv_sq_real lam m ht
    have hd_inv : HasDerivAt (fun t : ℝ ↦ (t - lam)⁻¹) (-((x - lam)⁻¹ ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - lam) 1 x := by
        simpa using (hasDerivAt_id x).sub_const lam
      convert h1.inv hx using 1
      rw [neg_div, one_div, inv_pow]
    have hd_pow : HasDerivAt (fun t : ℝ ↦ (t - lam)⁻¹ ^ (2 + m))
        (((2 + m : ℕ) : ℝ) * (x - lam)⁻¹ ^ (2 + m - 1) * (-((x - lam)⁻¹ ^ 2))) x := by
      simpa [Function.comp_def] using (hasDerivAt_pow (2 + m) (x - lam)⁻¹).comp x hd_inv
    rw [iteratedDeriv_succ, hev.deriv_eq, (hd_pow.const_mul _).deriv,
      Nat.factorial_succ (m + 1), Nat.cast_mul, pow_succ (-1 : ℝ)]
    have hpow : (x - lam)⁻¹ ^ (2 + m - 1) * (x - lam)⁻¹ ^ 2 = (x - lam)⁻¹ ^ (2 + (m + 1)) := by
      rw [← pow_add, show 2 + m - 1 + 2 = 2 + (m + 1) by omega]
    rw [show (-1 : ℝ) ^ m * (Nat.factorial (m + 1) : ℝ) *
        (((2 + m : ℕ) : ℝ) * (x - lam)⁻¹ ^ (2 + m - 1) * (-((x - lam)⁻¹ ^ 2))) =
      (-1 : ℝ) ^ m * (-1 : ℝ) * (((m + 2 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ)) *
        ((x - lam)⁻¹ ^ (2 + m - 1) * (x - lam)⁻¹ ^ 2) by
      push_cast; ring, hpow]

/-- Joint continuity on `[-1, 1] × (1, ∞)` of $\partial_x^k (F(\lambda, x)/(x - \lambda)^2)$ for
$k \le M + 1$. -/
lemma continuousOn_iteratedDeriv_div_sq {M : ℕ} {F : ℝ → ℝ → ℝ}
    (hF_cd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (F lam) (Set.Ioi 1))
    (hF_joint : ∀ k ≤ M + 1,
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (F p.1) p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1)) :
    ∀ k ≤ M + 1,
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun t ↦ F p.1 t / (t - p.1) ^ 2) p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) := by
  intro k hk
  have heq : Set.EqOn
      (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun t ↦ F p.1 t / (t - p.1) ^ 2) p.2)
      (fun p : ℝ × ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * iteratedDeriv j (F p.1) p.2 *
          ((-1 : ℝ) ^ (k - j) * (Nat.factorial (k - j + 1) : ℝ) *
            (p.2 - p.1)⁻¹ ^ (2 + (k - j))))
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) := by
    intro p hp
    dsimp only
    have hxl : p.2 - p.1 ≠ 0 := by linarith [(Set.mem_Icc.mp hp.1).2, Set.mem_Ioi.mp hp.2]
    have hF_at : ContDiffAt ℝ (k : WithTop ℕ∞) (F p.1) p.2 :=
      ((hF_cd p.1 hp.1).of_le (by exact_mod_cast hk)).contDiffAt (isOpen_Ioi.mem_nhds hp.2)
    have hinv_at : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t : ℝ ↦ (t - p.1)⁻¹ ^ 2) p.2 := by
      fun_prop (disch := exact hxl)
    have hfn : (fun t : ℝ ↦ F p.1 t / (t - p.1) ^ 2) =
        F p.1 * (fun t : ℝ ↦ (t - p.1)⁻¹ ^ 2) := by
      ext t; simp [div_eq_mul_inv]
    rw [hfn, iteratedDeriv_mul hF_at hinv_at]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_sub_inv_sq_real p.1 (k - j) hxl]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_finset_sum' _ fun j hj ↦ ?_
  have hj_le : j ≤ M + 1 := by have := Finset.mem_range.mp hj; omega
  have hden : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi (1 : ℝ), p.2 - p.1 ≠ 0 :=
    fun p hp ↦ by linarith [(Set.mem_Icc.mp hp.1).2, Set.mem_Ioi.mp hp.2]
  have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      (-1 : ℝ) ^ (k - j) * (Nat.factorial (k - j + 1) : ℝ) *
        (p.2 - p.1)⁻¹ ^ (2 + (k - j))) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) := by
    fun_prop (disch := assumption)
  exact (continuousOn_const.mul (hF_joint j hj_le)).mul hinv_cont

private lemma hasDerivAt_intervalIntegral_Ioi_of_continuousOn {G G' : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.2 p.1) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1))
    (hG' : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.2 p.1) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1))
    (hd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (fun t ↦ G t lam) (G' x lam) x)
    {x₀ : ℝ} (hx₀ : 1 < x₀) :
    HasDerivAt (fun x ↦ ∫ lam in (-1 : ℝ)..1, G x lam) (∫ lam in (-1 : ℝ)..1, G' x₀ lam) x₀ := by
  set δ : ℝ := (x₀ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set s : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
  have hs_mem : s ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_sub : Set.Icc (x₀ - δ) (x₀ + δ) ⊆ Set.Ioi (1 : ℝ) :=
    fun x hx ↦ Set.mem_Ioi.mpr (by have h1 := (Set.mem_Icc.mp hx).1; dsimp only [δ] at h1; linarith)
  have hK_sub : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (x₀ - δ) (x₀ + δ) ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1 := Set.prod_mono_right hs_sub
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG'.mono hK_sub)
  set B : ℝ := max B₀ 0
  have hG_slice : ∀ x ∈ s, ContinuousOn (G x) (Set.Icc (-1 : ℝ) 1) := fun x hx ↦
    hG.comp (continuous_id.prodMk continuous_const).continuousOn
      fun lam hlam ↦ ⟨hlam, hs_sub ⟨hx.1.le, hx.2.le⟩⟩
  have hG'_slice : ContinuousOn (G' x₀) (Set.Icc (-1 : ℝ) 1) :=
    hG'.comp (continuous_id.prodMk continuous_const).continuousOn fun lam hlam ↦ ⟨hlam, hx₀⟩
  have hF_meas : ∀ᶠ x in nhds x₀,
      MeasureTheory.AEStronglyMeasurable (G x) (MeasureTheory.volume.restrict (Set.uIoc (-1) 1)) :=
    Filter.eventually_of_mem hs_mem fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ((hG_slice x hx).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (G x₀) MeasureTheory.volume (-1) 1 :=
    (hG_slice x₀ (mem_of_mem_nhds hs_mem)).intervalIntegrable_of_Icc (by norm_num)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (G' x₀)
      (MeasureTheory.volume.restrict (Set.uIoc (-1) 1)) := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (hG'_slice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ lam ∂MeasureTheory.volume,
      lam ∈ Set.uIoc (-1 : ℝ) 1 → ∀ x ∈ s, ‖G' x lam‖ ≤ B := by
    refine .of_forall fun lam hlam x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    exact (hB₀ (lam, x) ⟨Set.Ioc_subset_Icc_self hlam, ⟨hx.1.le, hx.2.le⟩⟩).trans
      (le_max_left _ _)
  have h_diff : ∀ᵐ lam ∂MeasureTheory.volume,
      lam ∈ Set.uIoc (-1 : ℝ) 1 → ∀ x ∈ s, HasDerivAt (fun t ↦ G t lam) (G' x lam) x := by
    refine .of_forall fun lam hlam x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    exact hd lam (Set.Ioc_subset_Icc_self hlam) x (hs_sub ⟨hx.1.le, hx.2.le⟩)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

private lemma continuousOn_intervalIntegral_Ioi_of_continuousOn {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.2 p.1) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1)) :
    ContinuousOn (fun x ↦ ∫ lam in (-1 : ℝ)..1, G x lam) (Set.Ioi 1) := by
  intro x₀ hx₀
  rw [Set.mem_Ioi] at hx₀
  set δ : ℝ := (x₀ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set s : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
  have hs_mem : s ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_sub : Set.Icc (x₀ - δ) (x₀ + δ) ⊆ Set.Ioi (1 : ℝ) :=
    fun x hx ↦ Set.mem_Ioi.mpr (by have h1 := (Set.mem_Icc.mp hx).1; dsimp only [δ] at h1; linarith)
  have hK_sub : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (x₀ - δ) (x₀ + δ) ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1 := Set.prod_mono_right hs_sub
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.mono hK_sub)
  set B : ℝ := max B₀ 0
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hμ_fin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have h_meas : ∀ x ∈ s, MeasureTheory.AEStronglyMeasurable (G x) μ := fun x hx ↦ by
    have hc : ContinuousOn (G x) (Set.Icc (-1 : ℝ) 1) :=
      hG.comp (continuous_id.prodMk continuous_const).continuousOn
        fun lam hlam ↦ ⟨hlam, hs_sub ⟨hx.1.le, hx.2.le⟩⟩
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ x ∈ s, ∀ᵐ lam ∂μ, ‖G x lam‖ ≤ B := fun x hx ↦ by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun lam hlam ↦ ?_
    exact (hB₀ (lam, x) ⟨Set.Ioc_subset_Icc_self hlam, ⟨hx.1.le, hx.2.le⟩⟩).trans
      (le_max_left _ _)
  have h_cont : ∀ᵐ lam ∂μ, ContinuousOn (fun x ↦ G x lam) s := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun lam hlam ↦ ?_
    exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨Set.Ioc_subset_Icc_self hlam, hs_sub ⟨hx.1.le, hx.2.le⟩⟩
  have hcs := MeasureTheory.continuousOn_of_dominated h_meas h_bound
    (MeasureTheory.integrable_const B) h_cont
  have heq_μ : (fun x ↦ ∫ lam in (-1 : ℝ)..1, G x lam) = fun x ↦ ∫ lam, G x lam ∂μ :=
    funext fun _ ↦ intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
  rw [heq_μ]
  exact (hcs.continuousAt hs_mem).continuousWithinAt

/-- Twice continuous differentiability on $(1, \infty)$ of the connected radial integral
$x \mapsto \int_{-1}^1 (x - \lambda)^M \partial_x^{M-1}(F(\lambda, x) /
(x - \lambda)^2)\,d\lambda$. -/
theorem contDiffOn_connected_radial_Ioi {M : ℕ} (hM : 1 ≤ M) {F : ℝ → ℝ → ℝ}
    (hF_cd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (F lam) (Set.Ioi 1))
    (hF_joint : ∀ k ≤ M + 1,
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (F p.1) p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1)) :
    ContDiffOn ℝ 2 (fun x : ℝ ↦
      ∫ lam in (-1 : ℝ)..1, (x - lam) ^ M *
        iteratedDeriv (M - 1) (fun t ↦ F lam t / (t - lam) ^ 2) x) (Set.Ioi 1) := by
  have hTd := continuousOn_iteratedDeriv_div_sq hF_cd hF_joint
  let T : ℝ → ℝ → ℝ := fun lam t ↦ F lam t / (t - lam) ^ 2
  let H : ℝ → ℝ → ℝ := fun x lam ↦ (x - lam) ^ M * iteratedDeriv (M - 1) (T lam) x
  let H₁ : ℝ → ℝ → ℝ := fun x lam ↦
    (M : ℝ) * (x - lam) ^ (M - 1) * iteratedDeriv (M - 1) (T lam) x +
      (x - lam) ^ M * iteratedDeriv M (T lam) x
  let H₂ : ℝ → ℝ → ℝ := fun x lam ↦
    (M : ℝ) * ((M - 1 : ℕ) : ℝ) * (x - lam) ^ (M - 2) * iteratedDeriv (M - 1) (T lam) x +
      2 * (M : ℝ) * (x - lam) ^ (M - 1) * iteratedDeriv M (T lam) x +
      (x - lam) ^ M * iteratedDeriv (M + 1) (T lam) x
  have hT_cd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (T lam) (Set.Ioi 1) := by
    intro lam hlam
    have hden : ∀ x ∈ Set.Ioi (1 : ℝ), (x - lam) ^ 2 ≠ 0 :=
      fun x hx ↦ pow_ne_zero 2 (by linarith [hlam.2, Set.mem_Ioi.mp hx])
    exact (hF_cd lam hlam).div (by fun_prop) hden
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H p.2 p.1) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) :=
    ((continuousOn_snd.sub continuousOn_fst).pow M).mul (hTd (M - 1) (by omega))
  have hH1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H₁ p.2 p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) :=
    ((continuousOn_const.mul ((continuousOn_snd.sub continuousOn_fst).pow (M - 1))).mul
      (hTd (M - 1) (by omega))).add
      (((continuousOn_snd.sub continuousOn_fst).pow M).mul (hTd M (by omega)))
  have hH2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H₂ p.2 p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) :=
    (((continuousOn_const.mul ((continuousOn_snd.sub continuousOn_fst).pow (M - 2))).mul
      (hTd (M - 1) (by omega))).add
      ((continuousOn_const.mul ((continuousOn_snd.sub continuousOn_fst).pow (M - 1))).mul
        (hTd M (by omega)))).add
      (((continuousOn_snd.sub continuousOn_fst).pow M).mul (hTd (M + 1) (by omega)))
  have hd1 : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (fun t ↦ H t lam) (H₁ x lam) x := by
    intro lam hlam x hx
    have hTm1 : ContDiffAt ℝ (2 : WithTop ℕ∞) (iteratedDeriv (M - 1) (T lam)) x :=
      (contDiffOn_iteratedDeriv_Ioi (k := M - 1) (m := 2)
        (by simpa [show M - 1 + 2 = M + 1 by omega] using hT_cd lam hlam)).contDiffAt
        (isOpen_Ioi.mem_nhds hx)
    have hd_T : HasDerivAt (iteratedDeriv (M - 1) (T lam)) (iteratedDeriv M (T lam) x) x := by
      have hd := (hTm1.differentiableAt (by norm_num)).hasDerivAt
      rwa [← iteratedDeriv_succ, Nat.sub_add_cancel hM] at hd
    have hd_pow : HasDerivAt (fun t : ℝ ↦ (t - lam) ^ M) ((M : ℝ) * (x - lam) ^ (M - 1)) x := by
      simpa [Function.comp_def] using (hasDerivAt_pow M (x - lam)).comp x
        ((hasDerivAt_id x).sub_const lam)
    exact hd_pow.mul hd_T
  have hd2 : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (fun t ↦ H₁ t lam) (H₂ x lam) x := by
    intro lam hlam x hx
    have hTm1 : ContDiffAt ℝ (2 : WithTop ℕ∞) (iteratedDeriv (M - 1) (T lam)) x :=
      (contDiffOn_iteratedDeriv_Ioi (k := M - 1) (m := 2)
        (by simpa [show M - 1 + 2 = M + 1 by omega] using hT_cd lam hlam)).contDiffAt
        (isOpen_Ioi.mem_nhds hx)
    have hTm : ContDiffAt ℝ (1 : WithTop ℕ∞) (iteratedDeriv M (T lam)) x :=
      (contDiffOn_iteratedDeriv_Ioi (k := M) (m := 1) (hT_cd lam hlam)).contDiffAt
        (isOpen_Ioi.mem_nhds hx)
    have hd_Tm1 : HasDerivAt (iteratedDeriv (M - 1) (T lam)) (iteratedDeriv M (T lam) x) x := by
      have hd := (hTm1.differentiableAt (by norm_num)).hasDerivAt
      rwa [← iteratedDeriv_succ, Nat.sub_add_cancel hM] at hd
    have hd_Tm : HasDerivAt (iteratedDeriv M (T lam)) (iteratedDeriv (M + 1) (T lam) x) x := by
      have hd := (hTm.differentiableAt one_ne_zero).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    have hd_pow1 : HasDerivAt (fun t : ℝ ↦ (M : ℝ) * (t - lam) ^ (M - 1))
        ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * (x - lam) ^ (M - 2)) x := by
      simpa [Function.comp_def, Nat.sub_sub, mul_assoc] using
        ((hasDerivAt_pow (M - 1) (x - lam)).comp x ((hasDerivAt_id x).sub_const lam)).const_mul
          (M : ℝ)
    have hd_pow : HasDerivAt (fun t : ℝ ↦ (t - lam) ^ M) ((M : ℝ) * (x - lam) ^ (M - 1)) x := by
      simpa [Function.comp_def] using (hasDerivAt_pow M (x - lam)).comp x
        ((hasDerivAt_id x).sub_const lam)
    convert (hd_pow1.mul hd_Tm1).add (hd_pow.mul hd_Tm) using 1
    dsimp [H₂]; ring
  have hderiv1 : ∀ x₀ ∈ Set.Ioi (1 : ℝ), HasDerivAt (fun x ↦ ∫ lam in (-1 : ℝ)..1, H x lam)
      (∫ lam in (-1 : ℝ)..1, H₁ x₀ lam) x₀ :=
    fun _ hx₀ ↦ hasDerivAt_intervalIntegral_Ioi_of_continuousOn hH_cont hH1_cont hd1 hx₀
  have hderiv2 : ∀ x₀ ∈ Set.Ioi (1 : ℝ), HasDerivAt (fun x ↦ ∫ lam in (-1 : ℝ)..1, H₁ x lam)
      (∫ lam in (-1 : ℝ)..1, H₂ x₀ lam) x₀ :=
    fun _ hx₀ ↦ hasDerivAt_intervalIntegral_Ioi_of_continuousOn hH1_cont hH2_cont hd2 hx₀
  have h2_cont := continuousOn_intervalIntegral_Ioi_of_continuousOn hH2_cont
  have h1_cd : ContDiffOn ℝ 1 (fun x ↦ ∫ lam in (-1 : ℝ)..1, H₁ x lam) (Set.Ioi 1) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (hderiv2 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact h2_cont.congr fun t ht ↦ (hderiv2 t ht).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht ↦ (hderiv1 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact h1_cd.congr fun t ht ↦ (hderiv1 t ht).deriv

end

end Papers.arxiv_2308_05682
