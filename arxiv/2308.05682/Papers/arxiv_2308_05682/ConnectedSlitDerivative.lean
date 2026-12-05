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
import Papers.arxiv_2308_05682.ConnectedSlitFourier
import Papers.arxiv_2308_05682.SigmaModel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Connected Sigma-Model Parameter-Derivative Compatibility

Commutation of $\lambda_1$-derivatives with the $p$-Fourier transform of the Cauchy
quarter-Laplacian kernel in Section 2.2 of Yan V. Fyodorov (`arXiv:2308.05682v1`,
Eq. `\ref{corrGperf2}` and line 270).

## Main declarations

- `iteratedDerivWithin_fourierIntegral_quarterLaplacian_cauchyKernel`,
  `iteratedDeriv_fourierIntegral_quarterLaplacian_cauchyKernel`: commutation of arbitrary
  $\lambda_1$-derivatives with the $p$-Fourier transform of the Cauchy quarter-Laplacian kernel,
  matching `phiKernel` on `[1, ∞)` and `(1, ∞)` respectively.
- `fourierIntegral_sigmaConnectedKernel_eq_of_one_le`,
  `fourierIntegral_sigmaConnectedKernel_eq`: exact $(2\pi)^{-1}$-normalized $p$-Fourier
  transform of `sigmaConnectedKernel` in terms of `phiKernel` derivatives (Eq. `\ref{corrGperf2}`
  to line 270).

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 263–271, Eq. `\ref{corrGperf2}`).

## Formalization notes

- Line 270 defines $\phi(k, q)$ without the $(2\pi)^{-1}$ normalization factor from line 177; the
  $(2\pi)^{-1}$-normalized statements carry that factor explicitly.
-/

namespace Papers.arxiv_2308_05682

public section

private noncomputable def cauchyQ (γ t p q : ℝ) : ℝ :=
  quarterLaplacian (fun p' q' ↦ 2 * q' * γ / (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2)) p q

private lemma pos_cauchy_denom {γ t p q : ℝ} (hγ : 0 < γ) (ht : 0 < t) (hq : 0 < q) :
    0 < p ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2 := by
  have h1 : 0 ≤ 2 * γ * t * q := by positivity
  positivity

private lemma integrable_inv_add_sq {γ : ℝ} (hγ : 0 < γ) :
    MeasureTheory.Integrable (fun p : ℝ ↦ (p ^ 2 + γ ^ 2)⁻¹) := by
  have h0 := (integrable_inv_one_add_mul_sq (b := γ⁻¹) (inv_ne_zero hγ.ne')).const_mul (γ ^ 2)⁻¹
  refine h0.congr (.of_forall fun p ↦ ?_)
  dsimp only; field_simp [hγ.ne']; ring

private lemma cauchyQ_eq_inv_sum {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (p : ℝ) {q : ℝ}
    (hq : 0 < q) :
    let A : ℝ := p ^ 2 + q ^ 2 + γ ^ 2
    let B : ℝ := 2 * γ * q
    cauchyQ γ t p q =
      (-(γ / q) * A) * (A + B * t)⁻¹ ^ 2 +
        ((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) * (A + B * t)⁻¹ ^ 3 := by
  let K : ℝ → ℝ → ℝ := fun p' q' ↦ 2 * q' * γ / (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2)
  let Kp : ℝ → ℝ → ℝ := fun p' q' ↦
    -4 * q' * γ * p' / (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2) ^ 2
  let Kpp : ℝ → ℝ → ℝ := fun p' q' ↦
    4 * q' * γ * (3 * p' ^ 2 - (q' ^ 2 + 2 * γ * t * q' + γ ^ 2)) /
      (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2) ^ 3
  let Kq : ℝ → ℝ → ℝ := fun p' q' ↦
    2 * γ * (p' ^ 2 + γ ^ 2 - q' ^ 2) / (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2) ^ 2
  let Kqq : ℝ → ℝ → ℝ := fun p' q' ↦
    2 * γ * (-2 * q' * (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2) -
      2 * (p' ^ 2 + γ ^ 2 - q' ^ 2) * (2 * q' + 2 * γ * t)) /
      (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2) ^ 3
  have hp1 : ∀ p', HasDerivAt (fun p'' ↦ K p'' q) (Kp p' q) p' := by
    intro p'
    have hden : p' ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2 ≠ 0 :=
      (pos_cauchy_denom hγ ht hq).ne'
    have hd : HasDerivAt (fun p'' : ℝ ↦ p'' ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2) (2 * p') p' := by
      convert ((((hasDerivAt_pow 2 p').add_const (q ^ 2)).add_const (2 * γ * t * q)).add_const
        (γ ^ 2)) using 1
      simp
    refine ((hd.inv hden).const_mul (2 * q * γ)).congr_of_eventuallyEq
      (.of_forall fun p'' ↦ ?_) |>.congr_deriv ?_
    · dsimp [K]; ring
    · dsimp [Kp]; field_simp [hden]; ring
  have hp2 : HasDerivAt (fun p' ↦ Kp p' q) (Kpp p q) p := by
    have hden : p ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2 ≠ 0 := (pos_cauchy_denom hγ ht hq).ne'
    have hnum : HasDerivAt (fun p' : ℝ ↦ -4 * q * γ * p') (-4 * q * γ) p := by
      simpa using (hasDerivAt_id p).const_mul (-4 * q * γ)
    have hd1 : HasDerivAt (fun p' : ℝ ↦ p' ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2) (2 * p) p := by
      convert ((((hasDerivAt_pow 2 p).add_const (q ^ 2)).add_const (2 * γ * t * q)).add_const
        (γ ^ 2)) using 1
      simp
    have hden_d : HasDerivAt (fun p' : ℝ ↦ (p' ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2) ^ 2)
        (2 * (p ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2) * (2 * p)) p := by
      refine ((hasDerivAt_pow 2 (p ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2)).comp p hd1).congr_deriv
        ?_
      simp
    refine ((hnum.div hden_d (pow_ne_zero 2 hden)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [Kpp]; field_simp [hden]; ring
  have hq1 : ∀ q' > 0, HasDerivAt (fun q'' ↦ K p q'') (Kq p q') q' := by
    intro q' hq'
    have hden : p ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2 ≠ 0 := (pos_cauchy_denom hγ ht hq').ne'
    have hnum : HasDerivAt (fun q'' : ℝ ↦ 2 * q'' * γ) (2 * γ) q' := by
      simpa using ((hasDerivAt_id q').const_mul 2).mul_const γ
    have hden_d : HasDerivAt (fun q'' : ℝ ↦ p ^ 2 + q'' ^ 2 + 2 * γ * t * q'' + γ ^ 2)
        (2 * q' + 2 * γ * t) q' := by
      have h1 := ((hasDerivAt_pow 2 q').const_add (p ^ 2)).add
        ((hasDerivAt_id q').const_mul (2 * γ * t))
      refine ((h1.add_const (γ ^ 2)).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
    refine ((hnum.div hden_d hden).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [Kq]; field_simp [hden]; ring
  have hq2 : HasDerivAt (fun q' ↦ Kq p q') (Kqq p q) q := by
    have hden : p ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2 ≠ 0 := (pos_cauchy_denom hγ ht hq).ne'
    have hnum : HasDerivAt (fun q' : ℝ ↦ 2 * γ * (p ^ 2 + γ ^ 2 - q' ^ 2))
        (2 * γ * (-2 * q)) q := by
      have h1 := ((hasDerivAt_const q (p ^ 2 + γ ^ 2)).sub (hasDerivAt_pow 2 q)).const_mul (2 * γ)
      convert h1 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hden_d : HasDerivAt (fun q' : ℝ ↦ (p ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2) ^ 2)
        (2 * (p ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2) * (2 * q + 2 * γ * t)) q := by
      have h1 := ((hasDerivAt_pow 2 q).const_add (p ^ 2)).add
        ((hasDerivAt_id q).const_mul (2 * γ * t))
      have hd1 : HasDerivAt (fun q' : ℝ ↦ p ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2)
          (2 * q + 2 * γ * t) q :=
        ((h1.add_const (γ ^ 2)).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
      refine ((hasDerivAt_pow 2 (p ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2)).comp q hd1).congr_deriv
        ?_
      simp
    refine ((hnum.div hden_d (pow_ne_zero 2 hden)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [Kqq]; field_simp [hden]
  have hq_ev : (fun q' ↦ deriv (fun q'' ↦ K p q'') q') =ᶠ[nhds q] fun q' ↦ Kq p q' :=
    (eventually_gt_nhds hq).mono fun q' hq' ↦ (hq1 q' hq').deriv
  have hQ_eq : cauchyQ γ t p q = (1 / 4 : ℝ) * (Kpp p q + Kqq p q) := by
    rw [cauchyQ, quarterLaplacian_def, planarLaplacian_def]
    have hp_fn : (fun p' ↦ deriv (fun p'' ↦ K p'' q) p') = fun p' ↦ Kp p' q :=
      funext fun p' ↦ (hp1 p').deriv
    change (1 / 4 : ℝ) * (deriv (fun p' ↦ deriv (fun p'' ↦ K p'' q) p') p +
      deriv (fun q' ↦ deriv (fun q'' ↦ K p q'') q') q) = _
    rw [hp_fn, hp2.deriv, hq_ev.deriv_eq, hq2.deriv]
  rw [hQ_eq]
  dsimp only [Kpp, Kqq]
  have hD_eq : p ^ 2 + q ^ 2 + 2 * γ * t * q + γ ^ 2 =
      (p ^ 2 + q ^ 2 + γ ^ 2) + (2 * γ * q) * t := by ring
  have hD_ne : (p ^ 2 + q ^ 2 + γ ^ 2) + (2 * γ * q) * t ≠ 0 := by
    rw [← hD_eq]; exact (pos_cauchy_denom hγ ht hq).ne'
  rw [hD_eq]
  field_simp [hq.ne', hD_ne]
  ring

private lemma iteratedDeriv_inv_pow_linear (A B : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ (n : ℕ) {t : ℝ}, A + B * t ≠ 0 →
      iteratedDeriv n (fun s ↦ (A + B * s)⁻¹ ^ m) t =
        (-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((m + j : ℕ) : ℝ)) * B ^ n *
          (A + B * t)⁻¹ ^ (m + n)
  | 0, t, _ => by simp
  | n + 1, t, ht => by
    have hopen : IsOpen {s : ℝ | A + B * s ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hev : iteratedDeriv n (fun s ↦ (A + B * s)⁻¹ ^ m) =ᶠ[nhds t]
        fun s ↦ (-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((m + j : ℕ) : ℝ)) * B ^ n *
          (A + B * s)⁻¹ ^ (m + n) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact iteratedDeriv_inv_pow_linear A B hm n hs
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (A + B * s)⁻¹) (-B * (A + B * t)⁻¹ ^ 2) t := by
      have hd_den : HasDerivAt (fun s : ℝ ↦ A + B * s) B t := by
        simpa using ((hasDerivAt_id t).const_mul B).const_add A
      refine (hd_den.inv ht).congr_deriv ?_
      rw [neg_div, div_eq_mul_inv, inv_pow]; ring
    have hd_pow : HasDerivAt (fun s ↦ (A + B * s)⁻¹ ^ (m + n))
        (((m + n : ℕ) : ℝ) * (A + B * t)⁻¹ ^ (m + n - 1) * (-B * (A + B * t)⁻¹ ^ 2)) t := by
      simpa [Function.comp_def] using
        ((hasDerivAt_pow (m + n) (A + B * t)⁻¹).comp t hd_inv)
    rw [iteratedDeriv_succ, hev.deriv_eq, (hd_pow.const_mul _).deriv, Finset.prod_range_succ,
      pow_succ (-1 : ℝ), pow_succ B]
    have hpow_eq : (A + B * t)⁻¹ ^ (m + n - 1) * (A + B * t)⁻¹ ^ 2 =
        (A + B * t)⁻¹ ^ (m + (n + 1)) := by
      rw [← pow_add, show m + n - 1 + 2 = m + (n + 1) by omega]
    rw [show (-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((m + j : ℕ) : ℝ)) * B ^ n *
        (((m + n : ℕ) : ℝ) * (A + B * t)⁻¹ ^ (m + n - 1) * (-B * (A + B * t)⁻¹ ^ 2)) =
      (-1 : ℝ) ^ n * (-1 : ℝ) *
        ((∏ j ∈ Finset.range n, ((m + j : ℕ) : ℝ)) * ((m + n : ℕ) : ℝ)) *
        (B ^ n * B) * ((A + B * t)⁻¹ ^ (m + n - 1) * (A + B * t)⁻¹ ^ 2) by ring,
      hpow_eq]

private lemma prod_range_two_add_le (n : ℕ) :
    ∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ (n + 1), Nat.cast_mul,
      show n + 1 + 1 = 2 + n by omega, mul_comm ((2 + n : ℕ) : ℝ) _]
    exact mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)

private lemma prod_range_three_add_le (n : ℕ) :
    ∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ) ≤ (Nat.factorial (n + 2) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ (n + 2), Nat.cast_mul,
      show n + 2 + 1 = 3 + n by omega, mul_comm ((3 + n : ℕ) : ℝ) _]
    exact mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)

private lemma iteratedDeriv_cauchyQ_eq {γ : ℝ} (hγ : 0 < γ) {q : ℝ} (hq : 0 < q)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    let A : ℝ := p ^ 2 + q ^ 2 + γ ^ 2
    let B : ℝ := 2 * γ * q
    iteratedDeriv n (fun s ↦ cauchyQ γ s p q) t =
      (-(γ / q) * A) * ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ)) * B ^ n *
          (A + B * t)⁻¹ ^ (2 + n)) +
        ((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) *
          ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ)) * B ^ n *
            (A + B * t)⁻¹ ^ (3 + n)) := by
  intro A B
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hev : (fun s ↦ cauchyQ γ s p q) =ᶠ[nhds t]
      fun s ↦ (-(γ / q) * A) * (A + B * s)⁻¹ ^ 2 +
        ((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) * (A + B * s)⁻¹ ^ 3 := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact cauchyQ_eq_inv_sum hγ hs p hq
  have hden_s : ∀ s ∈ Set.Ioi (0 : ℝ), A + B * s ≠ 0 := fun s hs ↦ by
    have := pos_cauchy_denom (p := p) hγ hs hq
    dsimp [A, B]; linarith
  have hcd2 : ContDiffAt ℝ n (fun s ↦ (-(γ / q) * A) * (A + B * s)⁻¹ ^ 2) t := by
    have hne : A + B * t ≠ 0 := hden_s t ht
    fun_prop (disch := assumption)
  have hcd3 : ContDiffAt ℝ n
      (fun s ↦ ((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) * (A + B * s)⁻¹ ^ 3) t := by
    have hne : A + B * t ≠ 0 := hden_s t ht
    fun_prop (disch := assumption)
  have hsum : (fun s ↦ (-(γ / q) * A) * (A + B * s)⁻¹ ^ 2 +
      ((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) * (A + B * s)⁻¹ ^ 3) =
      (fun s ↦ (-(γ / q) * A) * (A + B * s)⁻¹ ^ 2) +
        (fun s ↦ ((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) * (A + B * s)⁻¹ ^ 3) := rfl
  have hpow2 : ContDiffAt ℝ n (fun s ↦ (A + B * s)⁻¹ ^ 2) t := by
    have hne : A + B * t ≠ 0 := hden_s t ht
    fun_prop (disch := assumption)
  have hpow3 : ContDiffAt ℝ n (fun s ↦ (A + B * s)⁻¹ ^ 3) t := by
    have hne : A + B * t ≠ 0 := hden_s t ht
    fun_prop (disch := assumption)
  rw [hev.iteratedDeriv_eq, hsum, iteratedDeriv_add hcd2 hcd3,
    iteratedDeriv_const_mul (-(γ / q) * A) hpow2,
    iteratedDeriv_const_mul ((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) hpow3,
    iteratedDeriv_inv_pow_linear A B (by omega) n (hden_s t ht),
    iteratedDeriv_inv_pow_linear A B (by omega) n (hden_s t ht)]

private lemma iteratedDeriv_cauchyQ_bound {γ : ℝ} (hγ : 0 < γ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    let C : ℝ :=
      ((Nat.factorial (n + 1) : ℝ) + (Nat.factorial (n + 2) : ℝ)) *
        (2 * γ * q) ^ n * (γ / q) / γ ^ (2 * n)
    0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ p : ℝ,
      |iteratedDeriv n (fun s ↦ cauchyQ γ s p q) t| ≤ C * (p ^ 2 + γ ^ 2)⁻¹ := by
  intro C
  refine ⟨by positivity, fun {t} ht p ↦ ?_⟩
  rw [iteratedDeriv_cauchyQ_eq hγ hq n ht p]
  set A : ℝ := p ^ 2 + q ^ 2 + γ ^ 2
  set B : ℝ := 2 * γ * q
  set D : ℝ := A + B * t
  have hD_pos : 0 < D := by dsimp [D, A, B]; have := pos_cauchy_denom (p := p) hγ ht hq; linarith
  have hA_le_D : A ≤ D := by dsimp [D, B]; linarith [show 0 ≤ 2 * γ * q * t by positivity]
  have hpg_le_D : p ^ 2 + γ ^ 2 ≤ D := by
    dsimp [D, A, B]; nlinarith [sq_nonneg q, show 0 ≤ 2 * γ * q * t by positivity]
  have hg2_le_D : γ ^ 2 ≤ D := le_trans (by linarith [sq_nonneg p]) hpg_le_D
  have hA2_pos : 0 ≤ A ^ 2 - 4 * γ ^ 2 * q ^ 2 := by
    have hqg : 2 * γ * q ≤ q ^ 2 + γ ^ 2 := by nlinarith [sq_nonneg (q - γ)]
    have hqg_le_A : 2 * γ * q ≤ A := by dsimp [A]; linarith [sq_nonneg p]
    nlinarith [show 0 ≤ 2 * γ * q by positivity]
  have hD_pow_ge : γ ^ (2 * n) * (p ^ 2 + γ ^ 2) ≤ D ^ (n + 1) := by
    have hpow : (γ ^ 2) ^ n ≤ D ^ n := pow_le_pow_left₀ (by positivity) hg2_le_D n
    rw [← pow_mul] at hpow
    rw [pow_succ]
    exact mul_le_mul hpow hpg_le_D (add_nonneg (sq_nonneg p) (sq_nonneg γ))
      (pow_nonneg hD_pos.le n)
  have hinv1 : A * D⁻¹ ^ (2 + n) ≤ (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹ := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hD_pos (2 + n))]
    have h1 : 1 ≤ D ^ (n + 1) * (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹ := by
      rw [← mul_inv_cancel₀ (by positivity : γ ^ (2 * n) * (p ^ 2 + γ ^ 2) ≠ 0)]
      exact mul_le_mul_of_nonneg_right hD_pow_ge (by positivity)
    calc A = A * 1 := (mul_one A).symm
      _ ≤ D * (D ^ (n + 1) * (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹) :=
          mul_le_mul hA_le_D h1 zero_le_one hD_pos.le
      _ = (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹ * D ^ (2 + n) := by
          rw [show 2 + n = (n + 1) + 1 by omega, pow_succ]; ring
  have hinv2 : (A ^ 2 - 4 * γ ^ 2 * q ^ 2) * D⁻¹ ^ (3 + n) ≤
      (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹ := by
    have hA2_le_D2 : A ^ 2 - 4 * γ ^ 2 * q ^ 2 ≤ D ^ 2 := by
      have hsq : A ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hA_le_D 2
      nlinarith [sq_nonneg (γ * q)]
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hD_pos (3 + n))]
    have h1 : 1 ≤ D ^ (n + 1) * (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹ := by
      rw [← mul_inv_cancel₀ (by positivity : γ ^ (2 * n) * (p ^ 2 + γ ^ 2) ≠ 0)]
      exact mul_le_mul_of_nonneg_right hD_pow_ge (by positivity)
    calc A ^ 2 - 4 * γ ^ 2 * q ^ 2
        = (A ^ 2 - 4 * γ ^ 2 * q ^ 2) * 1 := (mul_one _).symm
      _ ≤ D ^ 2 * (D ^ (n + 1) * (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹) :=
          mul_le_mul hA2_le_D2 h1 zero_le_one (sq_nonneg D)
      _ = (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹ * D ^ (3 + n) := by
          rw [show 3 + n = (n + 1) + 2 by omega, pow_add]; ring
  have hterm1 : |(-(γ / q) * A) * ((-1 : ℝ) ^ n *
      (∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ)) * B ^ n * D⁻¹ ^ (2 + n))| ≤
      (Nat.factorial (n + 1) : ℝ) * B ^ n * (γ / q) / γ ^ (2 * n) * (p ^ 2 + γ ^ 2)⁻¹ := by
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (div_pos hγ hq),
      abs_of_pos (by dsimp [A]; positivity : 0 < A), abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hprod_nn, abs_of_pos (pow_pos (by dsimp [B]; positivity : 0 < B) n),
      abs_of_pos (pow_pos (inv_pos.mpr hD_pos) (2 + n))]
    calc (γ / q * A) * ((∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ)) * B ^ n * D⁻¹ ^ (2 + n))
        = (∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ)) * B ^ n * (γ / q) * (A * D⁻¹ ^ (2 + n)) := by
          ring
      _ ≤ (Nat.factorial (n + 1) : ℝ) * B ^ n * (γ / q) * (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (prod_range_two_add_le n) (by positivity)) (by positivity)) hinv1 (by positivity)
            (by positivity)
      _ = (Nat.factorial (n + 1) : ℝ) * B ^ n * (γ / q) / γ ^ (2 * n) * (p ^ 2 + γ ^ 2)⁻¹ := by
          rw [mul_inv, ← mul_assoc]; ring
  have hterm2 : |((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) * ((-1 : ℝ) ^ n *
      (∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ)) * B ^ n * D⁻¹ ^ (3 + n))| ≤
      (Nat.factorial (n + 2) : ℝ) * B ^ n * (γ / q) / γ ^ (2 * n) * (p ^ 2 + γ ^ 2)⁻¹ := by
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hγ hq),
      abs_of_nonneg hA2_pos, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hprod_nn, abs_of_pos (pow_pos (by dsimp [B]; positivity : 0 < B) n),
      abs_of_pos (pow_pos (inv_pos.mpr hD_pos) (3 + n))]
    calc (γ / q * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) *
          ((∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ)) * B ^ n * D⁻¹ ^ (3 + n))
        = (∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ)) * B ^ n * (γ / q) *
            ((A ^ 2 - 4 * γ ^ 2 * q ^ 2) * D⁻¹ ^ (3 + n)) := by ring
      _ ≤ (Nat.factorial (n + 2) : ℝ) * B ^ n * (γ / q) * (γ ^ (2 * n) * (p ^ 2 + γ ^ 2))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (prod_range_three_add_le n) (by positivity)) (by positivity)) hinv2 (by positivity)
            (by positivity)
      _ = (Nat.factorial (n + 2) : ℝ) * B ^ n * (γ / q) / γ ^ (2 * n) * (p ^ 2 + γ ^ 2)⁻¹ := by
          rw [mul_inv, ← mul_assoc]; ring
  calc
    |_ + _| ≤ _ + _ := abs_add_le _ _
    _ ≤ _ := add_le_add hterm1 hterm2
    _ = C * (p ^ 2 + γ ^ 2)⁻¹ := by dsimp [C, B]; ring

private lemma integrable_exp_mul_I_iteratedDeriv_cauchyQ {γ : ℝ} (hγ : 0 < γ) (k : ℝ) {q : ℝ}
    (hq : 0 < q) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.Integrable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((iteratedDeriv n (fun s ↦ cauchyQ γ s p q) t : ℝ) : ℂ)) := by
  set C : ℝ :=
    ((Nat.factorial (n + 1) : ℝ) + (Nat.factorial (n + 2) : ℝ)) *
      (2 * γ * q) ^ n * (γ / q) / γ ^ (2 * n)
  have ⟨_, hbd⟩ := iteratedDeriv_cauchyQ_bound hγ hq n
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((iteratedDeriv n (fun s ↦ cauchyQ γ s p q) t : ℝ) : ℂ)) MeasureTheory.volume := by
    have hfun : (fun p : ℝ ↦ Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((iteratedDeriv n (fun s ↦ cauchyQ γ s p q) t : ℝ) : ℂ)) =
        fun p : ℝ ↦
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
            (((-(γ / q) * (p ^ 2 + q ^ 2 + γ ^ 2)) *
                ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ)) *
                  (2 * γ * q) ^ n * (p ^ 2 + q ^ 2 + γ ^ 2 + 2 * γ * q * t)⁻¹ ^ (2 + n)) +
              ((γ / q) * ((p ^ 2 + q ^ 2 + γ ^ 2) ^ 2 - 4 * γ ^ 2 * q ^ 2)) *
                ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ)) *
                  (2 * γ * q) ^ n *
                  (p ^ 2 + q ^ 2 + γ ^ 2 + 2 * γ * q * t)⁻¹ ^ (3 + n)) : ℝ) : ℂ) := by
      ext p; exact congrArg (Complex.exp _ * Complex.ofReal ·)
        (iteratedDeriv_cauchyQ_eq hγ hq n ht p)
    rw [hfun]
    have hden : ∀ p : ℝ, p ^ 2 + q ^ 2 + γ ^ 2 + 2 * γ * q * t ≠ 0 := fun p ↦ by
      have := pos_cauchy_denom (p := p) hγ ht hq; linarith
    have hinv_cont : Continuous (fun p : ℝ ↦ (p ^ 2 + q ^ 2 + γ ^ 2 + 2 * γ * q * t)⁻¹) :=
      continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.inv₀ (by fun_prop) (hden p)
    have hterm_cont : Continuous (fun p : ℝ ↦
        (-(γ / q) * (p ^ 2 + q ^ 2 + γ ^ 2)) *
            ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ)) *
              (2 * γ * q) ^ n * (p ^ 2 + q ^ 2 + γ ^ 2 + 2 * γ * q * t)⁻¹ ^ (2 + n)) +
          ((γ / q) * ((p ^ 2 + q ^ 2 + γ ^ 2) ^ 2 - 4 * γ ^ 2 * q ^ 2)) *
            ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ)) *
              (2 * γ * q) ^ n * (p ^ 2 + q ^ 2 + γ ^ 2 + 2 * γ * q * t)⁻¹ ^ (3 + n))) := by
      have h1 : Continuous fun p : ℝ ↦ (p ^ 2 + q ^ 2 + γ ^ 2 + 2 * γ * q * t)⁻¹ ^ (2 + n) :=
        hinv_cont.pow (2 + n)
      have h2 : Continuous fun p : ℝ ↦ (p ^ 2 + q ^ 2 + γ ^ 2 + 2 * γ * q * t)⁻¹ ^ (3 + n) :=
        hinv_cont.pow (3 + n)
      fun_prop
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
        continuous_const)).mul (Complex.continuous_ofReal.comp hterm_cont)).aestronglyMeasurable
  refine ((integrable_inv_add_sq hγ).const_mul C).mono' hmeas (.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hbd ht p

private lemma hasDerivAt_integral_iteratedDeriv_cauchyQ {γ : ℝ} (hγ : 0 < γ) (k : ℝ) {q : ℝ}
    (hq : 0 < q) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((iteratedDeriv n (fun r ↦ cauchyQ γ r p q) s : ℝ) : ℂ))
      (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((iteratedDeriv (n + 1) (fun r ↦ cauchyQ γ r p q) t : ℝ) : ℂ))
      t := by
  let sSet : Set ℝ := Set.Ioo (t / 2) (3 * t / 2)
  have hs : sSet ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℂ := fun s p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      ((iteratedDeriv n (fun r ↦ cauchyQ γ r p q) s : ℝ) : ℂ)
  let F' : ℝ → ℝ → ℂ := fun s p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      ((iteratedDeriv (n + 1) (fun r ↦ cauchyQ γ r p q) s : ℝ) : ℂ)
  set C : ℝ :=
    ((Nat.factorial ((n + 1) + 1) : ℝ) + (Nat.factorial ((n + 1) + 2) : ℝ)) *
      (2 * γ * q) ^ (n + 1) * (γ / q) / γ ^ (2 * (n + 1))
  have ⟨_, hbd⟩ := iteratedDeriv_cauchyQ_bound hγ hq (n + 1)
  have hF_meas : ∀ᶠ s in nhds t, MeasureTheory.AEStronglyMeasurable (F s) MeasureTheory.volume := by
    filter_upwards [hs] with s (hs' : s ∈ sSet)
    exact (integrable_exp_mul_I_iteratedDeriv_cauchyQ hγ k hq n
      (by linarith [hs'.1])).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F t) MeasureTheory.volume :=
    integrable_exp_mul_I_iteratedDeriv_cauchyQ hγ k hq n ht
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' t) MeasureTheory.volume :=
    (integrable_exp_mul_I_iteratedDeriv_cauchyQ hγ k hq (n + 1) ht).aestronglyMeasurable
  have h_bound : ∀ᵐ p ∂MeasureTheory.volume, ∀ s ∈ sSet, ‖F' s p‖ ≤ C * (p ^ 2 + γ ^ 2)⁻¹ := by
    refine .of_forall fun p s hs' ↦ ?_
    dsimp only [F']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hbd (by linarith [hs'.1]) p
  have h_diff : ∀ᵐ p ∂MeasureTheory.volume, ∀ s ∈ sSet, HasDerivAt (fun r ↦ F r p) (F' s p) s := by
    refine .of_forall fun p s hs' ↦ ?_
    have hs_pos : 0 < s := by linarith [hs'.1]
    set A : ℝ := p ^ 2 + q ^ 2 + γ ^ 2
    set B : ℝ := 2 * γ * q
    have hev : (fun r ↦ iteratedDeriv n (fun r' ↦ cauchyQ γ r' p q) r) =ᶠ[nhds s] fun r ↦
        (-(γ / q) * A) * ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((2 + j : ℕ) : ℝ)) * B ^ n *
            (A + B * r)⁻¹ ^ (2 + n)) +
          ((γ / q) * (A ^ 2 - 4 * γ ^ 2 * q ^ 2)) *
            ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((3 + j : ℕ) : ℝ)) * B ^ n *
              (A + B * r)⁻¹ ^ (3 + n)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with r hr
      exact iteratedDeriv_cauchyQ_eq hγ hq n hr p
    have hden_s : A + B * s ≠ 0 := by
      have := pos_cauchy_denom (p := p) hγ hs_pos hq; dsimp [A, B]; linarith
    have hd_real : HasDerivAt (fun r ↦ iteratedDeriv n (fun r' ↦ cauchyQ γ r' p q) r)
        (iteratedDeriv (n + 1) (fun r' ↦ cauchyQ γ r' p q) s) s := by
      have hdiff_s : DifferentiableAt ℝ
          (fun r ↦ iteratedDeriv n (fun r' ↦ cauchyQ γ r' p q) r) s :=
        (by fun_prop (disch := exact hden_s) : DifferentiableAt ℝ _ s).congr_of_eventuallyEq hev
      rw [iteratedDeriv_succ]
      exact hdiff_s.hasDerivAt
    exact (hd_real.ofReal_comp).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound ((integrable_inv_add_sq hγ).const_mul C) h_diff).2

private lemma integral_iteratedDeriv_cauchyQ_eq {γ : ℝ} (hγ : 0 < γ) (k : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ (n : ℕ) {t : ℝ}, 0 < t →
      iteratedDeriv n (fun s : ℝ ↦ ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          (cauchyQ γ s p q : ℂ)) t =
        ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          ((iteratedDeriv n (fun r ↦ cauchyQ γ r p q) t : ℝ) : ℂ)
  | 0, t, _ => by simp
  | n + 1, t, ht => by
    have hev : iteratedDeriv n (fun s : ℝ ↦ ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          (cauchyQ γ s p q : ℂ)) =ᶠ[nhds t]
        fun s : ℝ ↦ ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          ((iteratedDeriv n (fun r ↦ cauchyQ γ r p q) s : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact integral_iteratedDeriv_cauchyQ_eq hγ k hq n hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_integral_iteratedDeriv_cauchyQ hγ k hq n ht).deriv

private lemma contDiffAt_fourierIntegral_cauchyQ {γ : ℝ} (hγ : 0 < γ) (k : ℝ) {q : ℝ} (hq : 0 < q)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun s : ℝ ↦ ∫ p : ℝ,
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyQ γ s p q : ℂ)) t := by
  let f : ℝ → ℂ := fun s ↦ ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
    (cauchyQ γ s p q : ℂ)
  have hdiff : ∀ j : ℕ, ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f s) s := fun j s hs ↦ by
    have hev1 : iteratedDeriv j f =ᶠ[nhds s] fun r : ℝ ↦
        ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          ((iteratedDeriv j (fun u ↦ cauchyQ γ u p q) r : ℝ) : ℂ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦
        integral_iteratedDeriv_cauchyQ_eq hγ k hq j hr
    have hval := integral_iteratedDeriv_cauchyQ_eq hγ k hq (j + 1) hs
    exact ((hasDerivAt_integral_iteratedDeriv_cauchyQ hγ k hq j hs).congr_of_eventuallyEq
      hev1).congr_deriv hval.symm
  have hcd_all : ContDiffOn ℝ (n : WithTop ℕ∞) f (Set.Ioi 0) := by
    refine contDiffOn_of_continuousOn_differentiableOn_deriv (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · refine ContinuousOn.congr (fun s hs ↦ (hdiff j s hs).continuousAt.continuousWithinAt)
        fun s hs ↦ iteratedDerivWithin_of_isOpen isOpen_Ioi hs
    · intro s hs
      have hev : iteratedDerivWithin j f (Set.Ioi 0) =ᶠ[nhds s] iteratedDeriv j f :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦
          iteratedDerivWithin_of_isOpen isOpen_Ioi hr
      exact ((hdiff j s hs).differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  exact hcd_all.contDiffAt (isOpen_Ioi.mem_nhds ht)

/-- For $\gamma > 0$, $q > 0$, and $\lambda_1 \ge 1$, the $p$-Fourier transform of
$\partial_{\lambda_1}^n \mathcal{L}_{p,q}
\frac{2q\gamma}{p^2 + q^2 + 2\gamma\lambda_1 q + \gamma^2}$
equals the $n$-th derivative within $[1, \infty)$ of `fun t ↦ phiKernel γ t k (q : ℂ)`. -/
theorem iteratedDerivWithin_fourierIntegral_quarterLaplacian_cauchyKernel
    (γ : ℝ) (hγ : 0 < γ) {lam1 : ℝ} (hlam1 : 1 ≤ lam1) (k : ℝ) {q : ℝ} (hq : 0 < q)
    (n : ℕ) :
    (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      ((iteratedDeriv n (fun t ↦ quarterLaplacian
        (fun p' q' ↦ 2 * q' * γ / (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2)) p q)
        lam1 : ℝ) : ℂ)) =
      iteratedDerivWithin n (fun t ↦ phiKernel γ t k (q : ℂ)) (Set.Ici 1) lam1 := by
  let f : ℝ → ℂ := fun s ↦ ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
    (cauchyQ γ s p q : ℂ)
  have h1 : (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      ((iteratedDeriv n (fun t ↦ cauchyQ γ t p q) lam1 : ℝ) : ℂ)) = iteratedDeriv n f lam1 :=
    (integral_iteratedDeriv_cauchyQ_eq hγ k hq n (by linarith)).symm
  have hcd : ContDiffAt ℝ (n : WithTop ℕ∞) f lam1 :=
    contDiffAt_fourierIntegral_cauchyQ hγ k hq (by linarith) n
  have h2 : iteratedDeriv n f lam1 = iteratedDerivWithin n f (Set.Ici 1) lam1 :=
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) hcd hlam1).symm
  have h3 : Set.EqOn f (fun t ↦ phiKernel γ t k (q : ℂ)) (Set.Ici 1) := fun t ht ↦
    fourierIntegral_quarterLaplacian_cauchyKernel γ t hγ ht k hq
  exact h1.trans (h2.trans (iteratedDerivWithin_congr h3 hlam1))

/-- For $\gamma > 0$, $q > 0$, and $1 < \lambda_1$, the $p$-Fourier transform of
$\partial_{\lambda_1}^n \mathcal{L}_{p,q}
\frac{2q\gamma}{p^2 + q^2 + 2\gamma\lambda_1 q + \gamma^2}$
equals `iteratedDeriv n (fun t ↦ phiKernel γ t k (q : ℂ)) lam1`. -/
theorem iteratedDeriv_fourierIntegral_quarterLaplacian_cauchyKernel
    (γ : ℝ) (hγ : 0 < γ) {lam1 : ℝ} (hlam1 : 1 < lam1) (k : ℝ) {q : ℝ} (hq : 0 < q)
    (n : ℕ) :
    (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      ((iteratedDeriv n (fun t ↦ quarterLaplacian
        (fun p' q' ↦ 2 * q' * γ / (p' ^ 2 + q' ^ 2 + 2 * γ * t * q' + γ ^ 2)) p q)
        lam1 : ℝ) : ℂ)) =
      iteratedDeriv n (fun t ↦ phiKernel γ t k (q : ℂ)) lam1 := by
  have hev : (fun t ↦ ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      (cauchyQ γ t p q : ℂ)) =ᶠ[nhds lam1] fun t ↦ phiKernel γ t k (q : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam1] with t ht
    exact fourierIntegral_quarterLaplacian_cauchyKernel γ t hγ (le_of_lt ht) k hq
  rw [← hev.iteratedDeriv_eq]
  exact (integral_iteratedDeriv_cauchyQ_eq hγ k hq n (by linarith)).symm

/-- Eq. `\ref{corrGperf2}` Fourier transform in $p$ (`line 270`, $(2\pi)^{-1}$-normalized): for
$M \ge 1$ equivalent channels ($\gamma_c = \gamma_0 > 0$), $\lambda_1 \ge 1$, and $q > 0$, the
Fourier transform of `sigmaConnectedKernel` expands into derivatives within `[1, ∞)` of
`phiKernel`. -/
theorem fourierIntegral_sigmaConnectedKernel_eq_of_one_le {M : ℕ} (hM : 1 ≤ M)
    {γ₀ lam lam1 : ℝ} (hγ₀ : 0 < γ₀) (hlam1 : 1 ≤ lam1) (k : ℝ) {q : ℝ} (hq : 0 < q) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (sigmaConnectedKernel (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p q : ℂ)) =
      -((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ l ∈ Finset.Icc 1 M,
        ((Nat.choose M l : ℝ) : ℂ) *
          (((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ) : ℝ) : ℂ) *
          iteratedDerivWithin (l - 1) (fun t ↦ phiKernel γ₀ t k (q : ℂ)) (Set.Ici 1) lam1 := by
  have hcauchy_eq : ∀ t p' q' : ℝ,
      2 * q' * γ₀ / (p' ^ 2 + q' ^ 2 + 2 * γ₀ * q' * t + γ₀ ^ 2) =
      2 * q' * γ₀ / (p' ^ 2 + q' ^ 2 + 2 * γ₀ * t * q' + γ₀ ^ 2) := fun t p' q' ↦ by ring
  have hsum_fn : (fun p : ℝ ↦ Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      (sigmaConnectedKernel (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p q : ℂ)) =
      fun p : ℝ ↦ -(∑ l ∈ Finset.Icc 1 M,
        (((Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
            ((iteratedDeriv (l - 1) (fun t ↦ cauchyQ γ₀ t p q) lam1 : ℝ) : ℂ))) := by
    ext p
    rw [sigmaConnectedKernel_eq_binomial_sum hM hγ₀ hq hlam1]
    push_cast
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hq_eq : (fun t ↦ quarterLaplacian
        (fun p' q' ↦ 2 * q' * γ₀ / (p' ^ 2 + q' ^ 2 + 2 * γ₀ * q' * t + γ₀ ^ 2)) p q) =
        fun t ↦ cauchyQ γ₀ t p q := funext fun t ↦ by
      dsimp [cauchyQ]; simp_rw [hcauchy_eq t]
    rw [hq_eq]
    ring
  rw [hsum_fn, MeasureTheory.integral_neg, MeasureTheory.integral_finsetSum (Finset.Icc 1 M)]
  · rw [mul_neg, neg_mul]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    dsimp only [cauchyQ]
    rw [iteratedDerivWithin_fourierIntegral_quarterLaplacian_cauchyKernel
        γ₀ hγ₀ hlam1 k hq (l - 1)]
    push_cast; ring
  · intro l _
    exact (integrable_exp_mul_I_iteratedDeriv_cauchyQ hγ₀ k hq (l - 1) (by linarith)).const_mul _

/-- Eq. `\ref{corrGperf2}` Fourier transform in $p$ (`line 270`, $(2\pi)^{-1}$-normalized) for
$1 < \lambda_1$, using unrestricted `iteratedDeriv` of `phiKernel`. -/
theorem fourierIntegral_sigmaConnectedKernel_eq {M : ℕ} (hM : 1 ≤ M) {γ₀ lam lam1 : ℝ}
    (hγ₀ : 0 < γ₀) (hlam1 : 1 < lam1) (k : ℝ) {q : ℝ} (hq : 0 < q) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (sigmaConnectedKernel (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p q : ℂ)) =
      -((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ l ∈ Finset.Icc 1 M,
        ((Nat.choose M l : ℝ) : ℂ) *
          (((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) (fun t ↦ phiKernel γ₀ t k (q : ℂ)) lam1 := by
  have heq :=
    @fourierIntegral_sigmaConnectedKernel_eq_of_one_le M hM γ₀ lam lam1 hγ₀ hlam1.le k q hq
  rw [heq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  rw [← iteratedDerivWithin_fourierIntegral_quarterLaplacian_cauchyKernel
        γ₀ hγ₀ hlam1.le k hq (l - 1),
    iteratedDeriv_fourierIntegral_quarterLaplacian_cauchyKernel γ₀ hγ₀ hlam1 k hq (l - 1)]

end

end Papers.arxiv_2308_05682
