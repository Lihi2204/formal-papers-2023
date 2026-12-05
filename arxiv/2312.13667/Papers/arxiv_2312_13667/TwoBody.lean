module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Calogero-like model
   without rearrangement symmetry", arXiv:2312.13667 (v1), https://arxiv.org/abs/2312.13667,
   DOI: https://doi.org/10.3390/sym16010027. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.Polynomial
public import Papers.arxiv_2312_13667.Basic

/-!
# Two-Body Asymmetric Calogero-like Model (`A = 2`)

Jacobi-coordinate center-of-mass separation, exact generalized-Laguerre radial harmonic
oscillator eigenfunctions, symmetric bosonic/fermionic superpositions, asymmetric singular
barriers, spectral unfolding (`Lemma 1`), the three-parameter two-body asymmetric Hamiltonian
(`Theorem 2`), and the conditionally exactly solvable relativistic Dirac reduction (`Appendix`)
for M. Znojil, *Calogero-like model without rearrangement symmetry* (`arXiv:2312.13667v1`,
Sections 1, 2, and Appendix).
-/

public section

namespace Papers.arxiv_2312_13667

open scoped Topology
open Filter MeasureTheory Set

/-! ### 1. `A = 2` Jacobi Coordinate Separation (`Eq. (2)`–`(4)`) -/

/-- Orthogonal Jacobi coordinates `(R, X) = ((x_1 + x_2)/√2, (x_1 - x_2)/√2)` on `ℝ^2`. -/
noncomputable def jacobiTwo (x : Fin 2 → ℝ) : ℝ × ℝ :=
  ((x 0 + x 1) / Real.sqrt 2, (x 0 - x 1) / Real.sqrt 2)

/-- Inverse Jacobi transformation `(R, X) ↦ ((R + X)/√2, (R - X)/√2)` on `ℝ^2`. -/
noncomputable def invJacobiTwo (R X : ℝ) : Fin 2 → ℝ :=
  ![(R + X) / Real.sqrt 2, (R - X) / Real.sqrt 2]

@[simp] theorem jacobiTwo_fst (x : Fin 2 → ℝ) :
    (jacobiTwo x).1 = (x 0 + x 1) / Real.sqrt 2 := by simp [jacobiTwo]
@[simp] theorem jacobiTwo_snd (x : Fin 2 → ℝ) :
    (jacobiTwo x).2 = (x 0 - x 1) / Real.sqrt 2 := by simp [jacobiTwo]
@[simp] theorem invJacobiTwo_zero (R X : ℝ) :
    invJacobiTwo R X 0 = (R + X) / Real.sqrt 2 := by simp [invJacobiTwo]
@[simp] theorem invJacobiTwo_one (R X : ℝ) :
    invJacobiTwo R X 1 = (R - X) / Real.sqrt 2 := by simp [invJacobiTwo]

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
private lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'

/-- `jacobiTwo` is a left inverse to `invJacobiTwo`. -/
@[simp]
theorem jacobiTwo_invJacobiTwo (R X : ℝ) : jacobiTwo (invJacobiTwo R X) = (R, X) := by
  ext <;> simp only [jacobiTwo_fst, jacobiTwo_snd, invJacobiTwo_zero, invJacobiTwo_one]
  · rw [show ((R + X) / Real.sqrt 2 + (R - X) / Real.sqrt 2) / Real.sqrt 2 =
      (2 * R) / Real.sqrt 2 ^ 2 by ring, sq_sqrt_two]; ring
  · rw [show ((R + X) / Real.sqrt 2 - (R - X) / Real.sqrt 2) / Real.sqrt 2 =
      (2 * X) / Real.sqrt 2 ^ 2 by ring, sq_sqrt_two]; ring

/-- `invJacobiTwo` is a left inverse to `jacobiTwo`. -/
theorem invJacobiTwo_jacobiTwo (x : Fin 2 → ℝ) :
    invJacobiTwo (jacobiTwo x).1 (jacobiTwo x).2 = x := by
  ext i; fin_cases i <;> simp only [jacobiTwo_fst, jacobiTwo_snd]
  · change ((x 0 + x 1) / Real.sqrt 2 + (x 0 - x 1) / Real.sqrt 2) / Real.sqrt 2 = x 0
    rw [show ((x 0 + x 1) / Real.sqrt 2 + (x 0 - x 1) / Real.sqrt 2) / Real.sqrt 2 =
      (2 * x 0) / Real.sqrt 2 ^ 2 by ring, sq_sqrt_two]; ring
  · change ((x 0 + x 1) / Real.sqrt 2 - (x 0 - x 1) / Real.sqrt 2) / Real.sqrt 2 = x 1
    rw [show ((x 0 + x 1) / Real.sqrt 2 - (x 0 - x 1) / Real.sqrt 2) / Real.sqrt 2 =
      (2 * x 1) / Real.sqrt 2 ^ 2 by ring, sq_sqrt_two]; ring

/-- Orthogonality of the `A = 2` Jacobi transformation: `R^2 + X^2 = x_0^2 + x_1^2`. -/
theorem jacobiTwo_sq_add_sq (x : Fin 2 → ℝ) :
    (jacobiTwo x).1 ^ 2 + (jacobiTwo x).2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [jacobiTwo_fst, jacobiTwo_snd]
  rw [show ((x 0 + x 1) / Real.sqrt 2) ^ 2 + ((x 0 - x 1) / Real.sqrt 2) ^ 2 =
    (2 * (x 0 ^ 2 + x 1 ^ 2)) / Real.sqrt 2 ^ 2 by ring, sq_sqrt_two]; ring

/-- Relative distance identity `(x_0 - x_1)^2 = 2 X^2`. -/
theorem sub_sq_eq_two_mul_jacobiTwo_snd_sq (x : Fin 2 → ℝ) :
    (x 0 - x 1) ^ 2 = 2 * (jacobiTwo x).2 ^ 2 := by
  simp only [jacobiTwo_snd]
  rw [show 2 * ((x 0 - x 1) / Real.sqrt 2) ^ 2 =
    (2 * (x 0 - x 1) ^ 2) / Real.sqrt 2 ^ 2 by ring, sq_sqrt_two]; ring

/-- `X < 0` corresponds to the left Weyl chamber `W_{\{12\}}` (`x_0 < x_1`). -/
theorem jacobiTwo_snd_lt_zero_iff_mem_openWeylChamber_refl (x : Fin 2 → ℝ) :
    (jacobiTwo x).2 < 0 ↔ x ∈ openWeylChamber (Equiv.refl (Fin 2)) := by
  rw [jacobiTwo_snd, div_lt_iff₀ sqrt_two_pos, zero_mul, mem_openWeylChamber_iff]
  refine ⟨fun h i j hij => ?_, fun hx => by have := hx 0 1 (by decide); simp at this; linarith⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith

/-- `0 < X` corresponds to the right Weyl chamber `W_{\{21\}}` (`x_1 < x_0`). -/
theorem zero_lt_jacobiTwo_snd_iff_mem_openWeylChamber_swap (x : Fin 2 → ℝ) :
    0 < (jacobiTwo x).2 ↔ x ∈ openWeylChamber (Equiv.swap (0 : Fin 2) 1) := by
  rw [jacobiTwo_snd, lt_div_iff₀ sqrt_two_pos, zero_mul, mem_openWeylChamber_iff]
  refine ⟨fun h i j hij => ?_, fun hx => by have := hx 0 1 (by decide); simp at this; linarith⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith

/-- Collision locus membership for `A = 2` is equivalent to `X = 0`. -/
theorem mem_collisionLocus_two_iff_jacobiTwo_snd_eq_zero (x : Fin 2 → ℝ) :
    x ∈ collisionLocus 2 ↔ (jacobiTwo x).2 = 0 := by
  rw [mem_collisionLocus_iff_not_injective]
  simp only [jacobiTwo_snd, div_eq_zero_iff, sqrt_two_ne_zero, or_false]
  refine ⟨fun hninj => by_contra fun hne => hninj fun i j hij => ?_,
    fun hsub hinj => absurd (hinj (sub_eq_zero.mp hsub)) (by decide)⟩
  fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero]

private lemma iteratedDeriv_two_eq_of_eventually {f f' : ℝ → ℝ} {x f''x : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f''x x) :
    iteratedDeriv 2 f x = f''x := by
  have heq : deriv f =ᶠ[𝓝 x] f' := hf.mono fun _ ht => ht.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, hf'.deriv]

private lemma deriv_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b x : ℝ) :
    deriv (fun t => g (a * t + b)) x = a * deriv g (a * x + b) := by
  have h1 := ((hg.differentiable (by decide)).differentiableAt.hasDerivAt).comp x
    ((hasDerivAt_const_mul a).add_const b)
  simpa [Function.comp_def, mul_comm] using h1.deriv

private lemma iteratedDeriv_two_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b x : ℝ) :
    iteratedDeriv 2 (fun t => g (a * t + b)) x = a ^ 2 * iteratedDeriv 2 g (a * x + b) := by
  let h : ℝ → ℝ := fun u => g (u + b)
  have hh : ContDiff ℝ 2 h := hg.comp (contDiff_id.add contDiff_const)
  simpa [h, iteratedDeriv_comp_add_const] using congrFun (iteratedDeriv_comp_const_mul hh a) x

private lemma iteratedDeriv_two_mul_comp_affine {Φ φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hφ : ContDiff ℝ 2 φ) (c b₁ a b₂ t₀ : ℝ) :
    iteratedDeriv 2 (fun t => Φ (c * t + b₁) * φ (a * t + b₂)) t₀ =
      c ^ 2 * iteratedDeriv 2 Φ (c * t₀ + b₁) * φ (a * t₀ + b₂) +
        2 * c * a * deriv Φ (c * t₀ + b₁) * deriv φ (a * t₀ + b₂) +
        Φ (c * t₀ + b₁) * (a ^ 2 * iteratedDeriv 2 φ (a * t₀ + b₂)) := by
  have hΦc : ContDiff ℝ 2 (fun t => Φ (c * t + b₁)) :=
    hΦ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hφc : ContDiff ℝ 2 (fun t => φ (a * t + b₂)) :=
    hφ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  rw [show (fun t => Φ (c * t + b₁) * φ (a * t + b₂)) =
      (fun t => Φ (c * t + b₁)) * (fun t => φ (a * t + b₂)) from rfl,
    iteratedDeriv_mul hΦc.contDiffAt hφc.contDiffAt]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, iteratedDeriv_zero,
    iteratedDeriv_one, deriv_comp_affine hΦ, deriv_comp_affine hφ,
    iteratedDeriv_two_comp_affine hΦ, iteratedDeriv_two_comp_affine hφ]
  ring

private lemma coordLaplacian_two_expand (ψ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    coordLaplacian ψ x =
      iteratedDeriv 2 (fun t => ψ (Function.update x 0 t)) (x 0) +
        iteratedDeriv 2 (fun t => ψ (Function.update x 1 t)) (x 1) := by
  change ∑ m : Fin 2, iteratedDeriv 2 (fun t => ψ (Function.update x m t)) (x m) = _
  rw [Fin.sum_univ_two]

/-- Two-dimensional coordinate Laplacian of `Φ(R) * φ(X)` in Jacobi coordinates. -/
theorem coordLaplacian_jacobiTwo_mul {Φ φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hφ : ContDiff ℝ 2 φ)
    (x : Fin 2 → ℝ) :
    coordLaplacian (fun y => Φ (jacobiTwo y).1 * φ (jacobiTwo y).2) x =
      iteratedDeriv 2 Φ (jacobiTwo x).1 * φ (jacobiTwo x).2 +
        Φ (jacobiTwo x).1 * iteratedDeriv 2 φ (jacobiTwo x).2 := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc2 : c ^ 2 = 1 / 2 := by simp only [c, one_div, inv_pow, sq_sqrt_two]
  have h0 : (fun t => Φ (jacobiTwo (Function.update x 0 t)).1 *
      φ (jacobiTwo (Function.update x 0 t)).2) =
      fun t => Φ (c * t + x 1 / Real.sqrt 2) * φ (c * t + -(x 1 / Real.sqrt 2)) := by
    ext t; simp [jacobiTwo_fst, jacobiTwo_snd, Function.update_self, c]; ring_nf
  have h1 : (fun t => Φ (jacobiTwo (Function.update x 1 t)).1 *
      φ (jacobiTwo (Function.update x 1 t)).2) =
      fun t => Φ (c * t + x 0 / Real.sqrt 2) * φ (-c * t + x 0 / Real.sqrt 2) := by
    ext t; simp [jacobiTwo_fst, jacobiTwo_snd, Function.update_self, c]; ring_nf
  have ha1 : c * x 0 + x 1 / Real.sqrt 2 = (jacobiTwo x).1 := by simp [c, jacobiTwo_fst]; ring
  have ha2 : c * x 0 + -(x 1 / Real.sqrt 2) = (jacobiTwo x).2 := by simp [c, jacobiTwo_snd]; ring
  have hb1 : c * x 1 + x 0 / Real.sqrt 2 = (jacobiTwo x).1 := by simp [c, jacobiTwo_fst]; ring
  have hb2 : -c * x 1 + x 0 / Real.sqrt 2 = (jacobiTwo x).2 := by simp [c, jacobiTwo_snd]; ring
  rw [coordLaplacian_two_expand, h0, h1,
    iteratedDeriv_two_mul_comp_affine hΦ hφ, iteratedDeriv_two_mul_comp_affine hΦ hφ,
    ha1, ha2, hb1, hb2, show (-c) ^ 2 = 1 / 2 by rw [neg_sq, hc2], hc2]; ring

/-- Symmetric `A = 2` Calogero potential expressed in the relative coordinate `X`. -/
theorem symmetricCalogeroPotential_two_eq (ω C : ℝ) (x : Fin 2 → ℝ) :
    symmetricCalogeroPotential ω C x =
      (1 / 4 : ℝ) * ω ^ 2 * (jacobiTwo x).2 ^ 2 + C / (jacobiTwo x).2 ^ 2 := by
  change ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i,
    ((1 / 8 : ℝ) * ω ^ 2 * (x i - x j) ^ 2 + 2 * C / (x i - x j) ^ 2) = _
  rw [Fin.sum_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
  rw [sub_sq_eq_two_mul_jacobiTwo_snd_sq x, mul_div_mul_left C _ two_ne_zero]; ring

/-! ### 2. Radial Harmonic Oscillator and 1D Calogero Eigenfunctions (`Eq. (4)`, `(6)`, `(9)`) -/

/-- One-dimensional singular radial oscillator operator on `r > 0` (`Eq. (4)`). -/
noncomputable def radialCalogeroOp1D (ω C : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -iteratedDeriv 2 φ r + ((1 / 4 : ℝ) * ω ^ 2 * r ^ 2 + C / r ^ 2) * φ r

/-- Separation of center-of-mass motion (`Eq. (2)` to `Eq. (4)`). -/
theorem calogeroOperatorApply_jacobiTwo_mul {ω C : ℝ} {Φ φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hφ : ContDiff ℝ 2 φ)
    (hΦ_lin : ∀ R : ℝ, iteratedDeriv 2 Φ R = 0) (x : Fin 2 → ℝ) :
    calogeroOperatorApply ω C (fun y => Φ (jacobiTwo y).1 * φ (jacobiTwo y).2) x =
      Φ (jacobiTwo x).1 * radialCalogeroOp1D ω C φ (jacobiTwo x).2 := by
  change -coordLaplacian (fun y => Φ (jacobiTwo y).1 * φ (jacobiTwo y).2) x +
    symmetricCalogeroPotential ω C x * (Φ (jacobiTwo x).1 * φ (jacobiTwo x).2) = _
  rw [coordLaplacian_jacobiTwo_mul hΦ hφ x, hΦ_lin, symmetricCalogeroPotential_two_eq]
  simp only [radialCalogeroOp1D]; ring

/-- Exact `k`-th radial harmonic oscillator / 1D Calogero eigenfunction for `r > 0`:
`r^(ℓ + 1) * exp(-ω r^2 / 4) * L_k^{(ℓ + 1/2)}(ω r^2 / 2)`. -/
noncomputable def radialOscillatorEigenfun (ω ℓ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  r ^ (ℓ + 1) * Real.exp (-ω * r ^ 2 / 4) *
    (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (ω * r ^ 2 / 2)

private noncomputable def radialOscillatorEigenfunDeriv (ω ℓ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  ((ℓ + 1) / r - ω * r / 2) * radialOscillatorEigenfun ω ℓ k r +
    ω * r * (r ^ (ℓ + 1) * Real.exp (-ω * r ^ 2 / 4)) *
      (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).derivative.eval (ω * r ^ 2 / 2)

/-- Near-origin asymptotics `φ_k(r) / r^(ℓ + 1) → Ring.choose (ℓ + 1/2 + k) k` (`Eq. (6)`). -/
theorem tendsto_radialOscillatorEigenfun_div_rpow (ω ℓ : ℝ) (k : ℕ) :
    Tendsto (fun r => radialOscillatorEigenfun ω ℓ k r / r ^ (ℓ + 1))
      (𝓝[>] 0) (𝓝 (Ring.choose (ℓ + 1 / 2 + k) k)) := by
  have heq : (fun r => radialOscillatorEigenfun ω ℓ k r / r ^ (ℓ + 1)) =ᶠ[𝓝[>] 0]
      fun r => Real.exp (-ω * r ^ 2 / 4) *
        (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (ω * r ^ 2 / 2) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [radialOscillatorEigenfun]; field_simp [(Real.rpow_pos_of_pos hr (ℓ + 1)).ne']
  rw [tendsto_congr' heq, ← show Real.exp (-ω * (0 : ℝ) ^ 2 / 4) *
      (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (ω * (0 : ℝ) ^ 2 / 2) =
      Ring.choose (ℓ + 1 / 2 + k) k by simp [Polynomial.eval_zero_genLaguerre]]
  exact (by fun_prop : Continuous fun r : ℝ => Real.exp (-ω * r ^ 2 / 4) *
    (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k).eval (ω * r ^ 2 / 2)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds

/-- Nonvanishing of `Ring.choose (ℓ + 1/2 + k) k` for `ℓ > -1/2` (`Eq. (6)`). -/
theorem ring_choose_add_half_ne_zero {ℓ : ℝ} (hℓ : -(1 / 2 : ℝ) < ℓ) (k : ℕ) :
    Ring.choose (ℓ + 1 / 2 + k) k ≠ 0 := by
  induction k generalizing ℓ with
  | zero => simp
  | succ k ih =>
    have h := Ring.choose_smul_choose (ℓ + 1 / 2 + (k + 1 : ℕ))
      (show k ≤ k + 1 from Nat.le_succ k)
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at h
    have hid1 : ℓ + 1 / 2 + ((k : ℝ) + 1) - (k : ℝ) = ℓ + 3 / 2 := by ring
    have hid2 : ℓ + 1 / 2 + ((k : ℝ) + 1) = (ℓ + 1) + 1 / 2 + k := by ring
    rw [hid1, hid2] at h; intro hz; push_cast at hz; rw [hid2] at hz; rw [hz, mul_zero] at h
    rcases mul_eq_zero.mp h.symm with hih | hpos
    · exact ih (by linarith) hih
    · linarith

/-- Nonvanishing of `radialOscillatorEigenfun ω ℓ k` on `Set.Ioi 0` for `ℓ > -1/2`. -/
theorem exists_pos_radialOscillatorEigenfun_ne_zero (ω : ℝ) {ℓ : ℝ} (hℓ : -(1 / 2 : ℝ) < ℓ)
    (k : ℕ) :
    ∃ r ∈ Set.Ioi (0 : ℝ), radialOscillatorEigenfun ω ℓ k r ≠ 0 := by
  by_contra hall; push Not at hall
  exact ring_choose_add_half_ne_zero hℓ k (tendsto_nhds_unique
    (tendsto_radialOscillatorEigenfun_div_rpow ω ℓ k) (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with r hr; simp [hall r hr])))

private lemma hasDerivAt_radial_weight (ω ℓ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t ^ (ℓ + 1) * Real.exp (-ω * t ^ 2 / 4))
      (((ℓ + 1) / r - ω * r / 2) * (r ^ (ℓ + 1) * Real.exp (-ω * r ^ 2 / 4))) r := by
  have hd1 : HasDerivAt (fun t : ℝ => t ^ (ℓ + 1)) ((ℓ + 1) * r ^ ℓ) r := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := ℓ + 1) (Or.inl hr.ne')
  have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-ω * t ^ 2 / 4))
      ((-ω * (2 * r) / 4) * Real.exp (-ω * r ^ 2 / 4)) r := by
    simpa [mul_comm] using (((hasDerivAt_pow 2 r).const_mul (-ω)).div_const 4).exp
  refine (hd1.mul hd2).congr_deriv ?_
  rw [show r ^ (ℓ + 1) = r * r ^ ℓ by rw [Real.rpow_add hr, Real.rpow_one, mul_comm]]
  field_simp [hr.ne']; ring

private lemma hasDerivAt_radialOscillatorEigenfun (ω ℓ : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialOscillatorEigenfun ω ℓ k) (radialOscillatorEigenfunDeriv ω ℓ k r) r := by
  let L := Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k
  have hdL : HasDerivAt (fun t : ℝ => L.eval (ω * t ^ 2 / 2))
      (L.derivative.eval (ω * r ^ 2 / 2) * (ω * (2 * r) / 2)) r := by
    simpa [Function.comp_def] using (Polynomial.hasDerivAt L (ω * r ^ 2 / 2)).comp r
      (((hasDerivAt_pow 2 r).const_mul ω).div_const 2)
  refine ((hasDerivAt_radial_weight ω ℓ hr).mul hdL).congr_deriv ?_
  simp only [radialOscillatorEigenfun, radialOscillatorEigenfunDeriv]; ring

private lemma hasDerivAt_radialOscillatorEigenfun_deriv (ω ℓ : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialOscillatorEigenfunDeriv ω ℓ k)
      (((1 / 4 : ℝ) * ω ^ 2 * r ^ 2 + calogeroCoupling ℓ / r ^ 2 -
        ω * (2 * (k : ℝ) + ℓ + 3 / 2)) * radialOscillatorEigenfun ω ℓ k r) r := by
  let L := Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k
  have hcoeff : HasDerivAt (fun t : ℝ => (ℓ + 1) / t - ω * t / 2)
      (-(ℓ + 1) / r ^ 2 - ω / 2) r := by
    have ha : HasDerivAt (fun t : ℝ => (ℓ + 1) / t) (-(ℓ + 1) / r ^ 2) r := by
      convert (hasDerivAt_inv hr.ne').const_mul (ℓ + 1) using 1 <;> [ext t; skip] <;> ring
    have hb : HasDerivAt (fun t : ℝ => ω * t / 2) (ω / 2) r := by
      simpa using (((hasDerivAt_id r).const_mul ω).div_const 2)
    convert ha.sub hb using 1
  have hdL' : HasDerivAt (fun t : ℝ => L.derivative.eval (ω * t ^ 2 / 2))
      (L.derivative.derivative.eval (ω * r ^ 2 / 2) * (ω * (2 * r) / 2)) r := by
    simpa [Function.comp_def] using (Polynomial.hasDerivAt L.derivative (ω * r ^ 2 / 2)).comp r
      (((hasDerivAt_pow 2 r).const_mul ω).div_const 2)
  refine ((hcoeff.mul (hasDerivAt_radialOscillatorEigenfun ω ℓ k hr)).add
    (((hasDerivAt_const_mul ω).mul (hasDerivAt_radial_weight ω ℓ hr)).mul hdL')).congr_deriv ?_
  have hode := congrArg (Polynomial.eval (ω * r ^ 2 / 2))
    (Polynomial.genLaguerre_ode ℝ (ℓ + 1 / 2) k)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hode
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  rw [calogeroCoupling_def]; simp only [radialOscillatorEigenfun, radialOscillatorEigenfunDeriv]
  set g := r ^ (ℓ + 1) * Real.exp (-ω * r ^ 2 / 4)
  set y0 := L.eval (ω * r ^ 2 / 2)
  set y1 := L.derivative.eval (ω * r ^ 2 / 2)
  set y2 := L.derivative.derivative.eval (ω * r ^ 2 / 2)
  have hode' : (ω * r ^ 2 / 2) * y2 + (ℓ + 3 / 2 - ω * r ^ 2 / 2) * y1 + (k : ℝ) * y0 = 0 := by
    dsimp only [y0, y1, y2, L]; linear_combination hode
  have halg :
      (-(ℓ + 1) / r ^ 2 - ω / 2) * (g * y0) +
        ((ℓ + 1) / r - ω * r / 2) * (((ℓ + 1) / r - ω * r / 2) * (g * y0) + ω * r * g * y1) +
        ((ω * g + ω * r * (((ℓ + 1) / r - ω * r / 2) * g)) * y1 +
          ω * r * g * (y2 * (ω * (2 * r) / 2))) -
        ((1 / 4 : ℝ) * ω ^ 2 * r ^ 2 + (ℓ * (ℓ + 1)) / r ^ 2 -
          ω * (2 * (k : ℝ) + ℓ + 3 / 2)) * (g * y0) =
      2 * ω * g * ((ω * r ^ 2 / 2) * y2 + (ℓ + 3 / 2 - ω * r ^ 2 / 2) * y1 + (k : ℝ) * y0) := by
    field_simp [hr.ne']; ring
  linear_combination halg + (2 * ω * g) * hode'

/-- Exact radial oscillator eigenvalue equation (`Eq. (9)`): for `r > 0`,
`radialCalogeroOp1D ω (calogeroCoupling ℓ) (radialOscillatorEigenfun ω ℓ k) r =
  ω * (2 * k + ℓ + 3/2) * radialOscillatorEigenfun ω ℓ k r`. -/
theorem radialCalogeroOp1D_radialOscillatorEigenfun (ω ℓ : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    radialCalogeroOp1D ω (calogeroCoupling ℓ) (radialOscillatorEigenfun ω ℓ k) r =
      ω * (2 * (k : ℝ) + ℓ + 3 / 2) * radialOscillatorEigenfun ω ℓ k r := by
  have hd2 := iteratedDeriv_two_eq_of_eventually
    (eventually_of_mem (Ioi_mem_nhds hr) fun _ ht => hasDerivAt_radialOscillatorEigenfun ω ℓ k ht)
    (hasDerivAt_radialOscillatorEigenfun_deriv ω ℓ k hr)
  simp only [radialCalogeroOp1D, hd2]; ring

/-- Unit-frequency (`ω = 2`) specialization yielding eigenvalues `4 k + 2 ℓ + 3` (`Eq. (9)`). -/
theorem radialCalogeroOp1D_two_radialOscillatorEigenfun (ℓ : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    radialCalogeroOp1D 2 (calogeroCoupling ℓ) (radialOscillatorEigenfun 2 ℓ k) r =
      (4 * (k : ℝ) + 2 * ℓ + 3) * radialOscillatorEigenfun 2 ℓ k r := by
  rw [radialCalogeroOp1D_radialOscillatorEigenfun 2 ℓ k hr]; ring

/-- Square-integrability of `radialOscillatorEigenfun ω ℓ k` on `(0, ∞)` for `ω > 0`, `ℓ > -1/2`. -/
theorem integrableOn_sq_radialOscillatorEigenfun {ω ℓ : ℝ} (hω : 0 < ω)
    (hℓ : -(1 / 2 : ℝ) < ℓ) (k : ℕ) :
    IntegrableOn (fun r => (radialOscillatorEigenfun ω ℓ k r) ^ 2) (Set.Ioi 0) := by
  let P := (Polynomial.genLaguerre ℝ (ℓ + 1 / 2) k) ^ 2
  have hsum_int : IntegrableOn (fun r : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1),
      (P.coeff j * (ω / 2) ^ j) *
        (r ^ (2 * ℓ + 2 + 2 * (j : ℝ)) * Real.exp (-(ω / 2) * r ^ 2))) (Set.Ioi 0) := by
    induction Finset.range (P.natDegree + 1) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hj : -1 < 2 * ℓ + 2 + 2 * (a : ℝ) := by
        linarith [show (0 : ℝ) ≤ 2 * (a : ℝ) by positivity]
      exact (Integrable.const_mul
        (integrableOn_rpow_mul_exp_neg_mul_sq (by linarith) hj) _).add ih
  refine hsum_int.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hrpos : 0 < r := hr
  have hpoly : P.eval (ω * r ^ 2 / 2) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (ω * r ^ 2 / 2) ^ j := by
    rw [Polynomial.eval_eq_sum_range]
  have hrpow1 : (r ^ (ℓ + 1)) ^ 2 = r ^ (2 * ℓ + 2) := by
    rw [← Real.rpow_natCast (r ^ (ℓ + 1)) 2, ← Real.rpow_mul hrpos.le]; congr 1; ring
  have hexp : (Real.exp (-ω * r ^ 2 / 4)) ^ 2 = Real.exp (-(ω / 2) * r ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j * (ω / 2) ^ j) *
          (r ^ (2 * ℓ + 2 + 2 * (j : ℝ)) * Real.exp (-(ω / 2) * r ^ 2))
      = (r ^ (2 * ℓ + 2) * Real.exp (-(ω / 2) * r ^ 2)) *
          ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (ω * r ^ 2 / 2) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.rpow_add hrpos, show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_mul]; ring
    _ = (radialOscillatorEigenfun ω ℓ k r) ^ 2 := by
        dsimp only [P]
        rw [← hpoly, ← hrpow1, ← hexp, radialOscillatorEigenfun, Polynomial.eval_pow]; ring

/-! ### 3. Symmetric Bosonic and Fermionic Superpositions (`Eq. (7)`) -/

/-- Bosonic (spatially symmetric) superposition `(φ(X) + φ(-X)) / √2` (`Eq. (7)`). -/
noncomputable def bosonicSuperposition (φ : ℝ → ℝ) (X : ℝ) : ℝ := (φ X + φ (-X)) / Real.sqrt 2

/-- Fermionic (spatially antisymmetric) superposition `(φ(X) - φ(-X)) / √2` (`Eq. (7)`). -/
noncomputable def fermionicSuperposition (φ : ℝ → ℝ) (X : ℝ) : ℝ := (φ X - φ (-X)) / Real.sqrt 2

/-- Zero-extension of a function on `(0, ∞)` to `ℝ` (`X ↦ if 0 < X then φ X else 0`). -/
noncomputable def halfLineExtend (φ : ℝ → ℝ) (X : ℝ) : ℝ := if 0 < X then φ X else 0

@[simp] theorem bosonicSuperposition_neg (φ : ℝ → ℝ) (X : ℝ) :
    bosonicSuperposition φ (-X) = bosonicSuperposition φ X := by
  simp only [bosonicSuperposition, neg_neg, add_comm]

@[simp] theorem fermionicSuperposition_neg (φ : ℝ → ℝ) (X : ℝ) :
    fermionicSuperposition φ (-X) = -fermionicSuperposition φ X := by
  simp only [fermionicSuperposition, neg_neg]; ring

@[simp] theorem halfLineExtend_of_pos (φ : ℝ → ℝ) {X : ℝ} (hX : 0 < X) :
    halfLineExtend φ X = φ X := ite_eq_left hX

@[simp] theorem halfLineExtend_of_nonpos (φ : ℝ → ℝ) {X : ℝ} (hX : X ≤ 0) :
    halfLineExtend φ X = 0 := ite_eq_right (not_lt.mpr hX)

private lemma iteratedDeriv_two_congr_nhds {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    iteratedDeriv 2 f x = iteratedDeriv 2 g x := by
  have hd1 : deriv f =ᶠ[𝓝 x] deriv g := h.eventuallyEq_nhds.mono fun _ ht => ht.deriv_eq
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq,
    ← iteratedDeriv_one (f := g), ← iteratedDeriv_succ (n := 1) (f := g)]

private lemma iteratedDeriv_two_eq_zero_of_eventually_zero {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, f t = 0) :
    iteratedDeriv 2 f x = 0 := by
  rw [iteratedDeriv_two_congr_nhds (hf : f =ᶠ[𝓝 x] fun _ => 0), iteratedDeriv_succ,
    iteratedDeriv_one]; simp

private lemma radialCalogeroOp1D_halfLineExtend {ω C E : ℝ} {φ : ℝ → ℝ}
    (hsol : ∀ r > 0, radialCalogeroOp1D ω C φ r = E * φ r) {X : ℝ} (hX : X ≠ 0) :
    radialCalogeroOp1D ω C (halfLineExtend φ) X = E * halfLineExtend φ X := by
  rcases lt_or_gt_of_ne hX with hneg | hpos
  · have hev : ∀ᶠ t in 𝓝 X, halfLineExtend φ t = 0 := by
      filter_upwards [Iio_mem_nhds hneg] with t ht; exact halfLineExtend_of_nonpos φ ht.le
    simp only [radialCalogeroOp1D, iteratedDeriv_two_eq_zero_of_eventually_zero hev,
      halfLineExtend_of_nonpos φ hneg.le, mul_zero, neg_zero, add_zero]
  · have hev : halfLineExtend φ =ᶠ[𝓝 X] φ := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht; exact halfLineExtend_of_pos φ ht
    simp only [radialCalogeroOp1D, iteratedDeriv_two_congr_nhds hev, halfLineExtend_of_pos φ hpos]
    exact hsol X hpos

private lemma radialCalogeroOp1D_reflect_halfLineExtend {ω C E : ℝ} {φ : ℝ → ℝ}
    (hsol : ∀ r > 0, radialCalogeroOp1D ω C φ r = E * φ r) {X : ℝ} (hX : X ≠ 0) :
    radialCalogeroOp1D ω C (fun t => halfLineExtend φ (-t)) X = E * halfLineExtend φ (-X) := by
  have h := radialCalogeroOp1D_halfLineExtend hsol (neg_ne_zero.mpr hX)
  simp only [radialCalogeroOp1D, neg_sq] at h ⊢
  rw [show iteratedDeriv 2 (fun t => halfLineExtend φ (-t)) X =
    iteratedDeriv 2 (halfLineExtend φ) (-X) by rw [iteratedDeriv_comp_neg]; simp]; exact h

/-- Double degeneracy of the symmetric two-body Calogero model (`Eq. (7)`): `bosonicSuperposition`
and `fermionicSuperposition` of `halfLineExtend φ` are linearly independent eigenfunctions on
`ℝ \ {0}` with the same eigenvalue `E`. -/
theorem bosonic_fermionic_eigenfunctions {ω C E : ℝ} {φ : ℝ → ℝ}
    (hsol : ∀ r > 0, radialCalogeroOp1D ω C φ r = E * φ r)
    (hnondeg : ∃ r > 0, φ r ≠ 0) :
    (∀ X ≠ 0, radialCalogeroOp1D ω C (bosonicSuperposition (halfLineExtend φ)) X =
      E * bosonicSuperposition (halfLineExtend φ) X) ∧
    (∀ X ≠ 0, radialCalogeroOp1D ω C (fermionicSuperposition (halfLineExtend φ)) X =
      E * fermionicSuperposition (halfLineExtend φ) X) ∧
    (∀ c₁ c₂ : ℝ,
      (∀ X : ℝ, c₁ * bosonicSuperposition (halfLineExtend φ) X +
        c₂ * fermionicSuperposition (halfLineExtend φ) X = 0) →
      c₁ = 0 ∧ c₂ = 0) := by
  let ψ := halfLineExtend φ
  have hlin : ∀ (s : ℝ) {X : ℝ}, X ≠ 0 →
      radialCalogeroOp1D ω C (fun t => (ψ t + s * ψ (-t)) / Real.sqrt 2) X =
        E * ((ψ X + s * ψ (-X)) / Real.sqrt 2) := by
    intro s X hX; rcases lt_or_gt_of_ne hX with hneg | hpos
    · have hev : (fun t => (ψ t + s * ψ (-t)) / Real.sqrt 2) =ᶠ[𝓝 X]
          fun t => (s / Real.sqrt 2) * ψ (-t) := by
        filter_upwards [Iio_mem_nhds hneg] with t ht
        simp only [ψ, halfLineExtend_of_nonpos φ ht.le]; ring
      have h2 := radialCalogeroOp1D_reflect_halfLineExtend hsol hX
      simp only [radialCalogeroOp1D] at h2 ⊢; dsimp only [ψ]
      rw [iteratedDeriv_two_congr_nhds hev, iteratedDeriv_const_mul_field,
        halfLineExtend_of_nonpos φ hneg.le]; linear_combination (s / Real.sqrt 2) * h2
    · have hev : (fun t => (ψ t + s * ψ (-t)) / Real.sqrt 2) =ᶠ[𝓝 X]
          fun t => (1 / Real.sqrt 2) * ψ t := by
        filter_upwards [Ioi_mem_nhds hpos] with t ht
        have htpos : 0 < t := ht
        simp only [ψ, halfLineExtend_of_nonpos φ (by linarith : -t ≤ 0)]; ring
      have h1 := radialCalogeroOp1D_halfLineExtend hsol hX
      simp only [radialCalogeroOp1D] at h1 ⊢; dsimp only [ψ]
      rw [iteratedDeriv_two_congr_nhds hev, iteratedDeriv_const_mul_field,
        halfLineExtend_of_nonpos φ (by linarith : -X ≤ 0)]
      linear_combination (1 / Real.sqrt 2) * h1
  refine ⟨fun X hX => ?_, fun X hX => ?_, fun c₁ c₂ hcomb => ?_⟩
  · rw [show bosonicSuperposition ψ = fun t => (ψ t + 1 * ψ (-t)) / Real.sqrt 2 by
      ext t; simp [bosonicSuperposition]]
    simpa using hlin 1 hX
  · rw [show fermionicSuperposition ψ = fun t => (ψ t + (-1) * ψ (-t)) / Real.sqrt 2 by
      ext t; simp only [fermionicSuperposition]; ring]
    simpa [sub_eq_add_neg] using hlin (-1) hX
  · obtain ⟨r, hr, hφr⟩ := hnondeg
    have hpos := hcomb r; have hneg := hcomb (-r)
    simp only [bosonicSuperposition, fermionicSuperposition, halfLineExtend_of_pos φ hr,
      halfLineExtend_of_nonpos φ (by linarith : -r ≤ 0), neg_neg, add_zero, sub_zero] at hpos hneg
    have hnz : φ r / Real.sqrt 2 ≠ 0 := div_ne_zero hφr sqrt_two_ne_zero
    have hsum : (c₁ + c₂) * (φ r / Real.sqrt 2) = 0 := by linear_combination hpos
    have hdiff : (c₁ - c₂) * (φ r / Real.sqrt 2) = 0 := by linear_combination hneg
    have hc12 : c₁ + c₂ = 0 := (mul_eq_zero.mp hsum).resolve_right hnz
    have hc12' : c₁ - c₂ = 0 := (mul_eq_zero.mp hdiff).resolve_right hnz
    exact ⟨by linarith, by linarith⟩

/-- Twisted full-line superposition `(φ(X) + q φ(-X)) / √2` generalizing the bosonic (`q = 1`)
and fermionic (`q = -1`) superpositions (`ψ(-X) = q ψ(X)` on `(0, ∞)`). -/
noncomputable def twistedSuperposition (q : ℝ) (φ : ℝ → ℝ) (X : ℝ) : ℝ :=
  (φ X + q * φ (-X)) / Real.sqrt 2

theorem twistedSuperposition_def (q : ℝ) (φ : ℝ → ℝ) :
    twistedSuperposition q φ = fun X => (φ X + q * φ (-X)) / Real.sqrt 2 := by
  funext X; simp [twistedSuperposition]

@[simp]
theorem twistedSuperposition_one (φ : ℝ → ℝ) (X : ℝ) :
    twistedSuperposition 1 φ X = bosonicSuperposition φ X := by
  simp [twistedSuperposition, bosonicSuperposition]

@[simp]
theorem twistedSuperposition_neg_one (φ : ℝ → ℝ) (X : ℝ) :
    twistedSuperposition (-1) φ X = fermionicSuperposition φ X := by
  simp [twistedSuperposition, fermionicSuperposition, sub_eq_add_neg]

@[simp]
theorem twistedSuperposition_halfLineExtend_of_pos (q : ℝ) (φ : ℝ → ℝ) {X : ℝ} (hX : 0 < X) :
    twistedSuperposition q (halfLineExtend φ) X = φ X / Real.sqrt 2 := by
  simp [twistedSuperposition, halfLineExtend_of_pos φ hX,
    halfLineExtend_of_nonpos φ (by linarith : -X ≤ 0)]

@[simp]
theorem twistedSuperposition_halfLineExtend_of_neg (q : ℝ) (φ : ℝ → ℝ) {X : ℝ} (hX : X < 0) :
    twistedSuperposition q (halfLineExtend φ) X = q * φ (-X) / Real.sqrt 2 := by
  simp [twistedSuperposition, halfLineExtend_of_nonpos φ hX.le,
    halfLineExtend_of_pos φ (neg_pos.mpr hX), mul_div_assoc]

theorem twistedSuperposition_halfLineExtend_neg_eq_mul (q : ℝ) (φ : ℝ → ℝ) {X : ℝ} (hX : 0 < X) :
    twistedSuperposition q (halfLineExtend φ) (-X) =
      q * twistedSuperposition q (halfLineExtend φ) X := by
  simp only [twistedSuperposition_halfLineExtend_of_pos q φ hX,
    twistedSuperposition_halfLineExtend_of_neg q φ (neg_lt_zero.mpr hX), neg_neg]
  ring

/-- For any radial eigenfunction `φ` on `(0, ∞)` with eigenvalue `E` and any twist parameter
`q : ℝ`, `twistedSuperposition q (halfLineExtend φ)` is an eigenfunction of `radialCalogeroOp1D`
on `ℝ \ {0}` with the same eigenvalue `E`. -/
theorem twistedSuperposition_eigenfun {ω C E : ℝ} {φ : ℝ → ℝ}
    (hsol : ∀ r > 0, radialCalogeroOp1D ω C φ r = E * φ r) (q : ℝ) {X : ℝ} (hX : X ≠ 0) :
    radialCalogeroOp1D ω C (twistedSuperposition q (halfLineExtend φ)) X =
      E * twistedSuperposition q (halfLineExtend φ) X := by
  let ψ := halfLineExtend φ
  rcases lt_or_gt_of_ne hX with hneg | hpos
  · have hev : twistedSuperposition q ψ =ᶠ[𝓝 X] fun t => (q / Real.sqrt 2) * ψ (-t) := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      simp only [twistedSuperposition, ψ, halfLineExtend_of_nonpos φ ht.le]; ring
    have h2 := radialCalogeroOp1D_reflect_halfLineExtend hsol hX
    simp only [radialCalogeroOp1D] at h2 ⊢
    rw [iteratedDeriv_two_congr_nhds hev, iteratedDeriv_const_mul_field,
      twistedSuperposition_halfLineExtend_of_neg q φ hneg]
    have h2' : -iteratedDeriv 2 (fun t => halfLineExtend φ (-t)) X +
        ((1 / 4 : ℝ) * ω ^ 2 * X ^ 2 + C / X ^ 2) * φ (-X) = E * φ (-X) := by
      simpa only [halfLineExtend_of_pos φ (neg_pos.mpr hneg)] using h2
    have hgoal : E * (q * φ (-X) / Real.sqrt 2) = (q / Real.sqrt 2) * (E * φ (-X)) := by ring
    rw [hgoal]
    linear_combination (q / Real.sqrt 2) * h2'
  · have hev : twistedSuperposition q ψ =ᶠ[𝓝 X] fun t => (1 / Real.sqrt 2) * ψ t := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      have htpos : 0 < t := ht
      simp only [twistedSuperposition, ψ, halfLineExtend_of_nonpos φ (by linarith : -t ≤ 0)]; ring
    have h1 := radialCalogeroOp1D_halfLineExtend hsol hX
    simp only [radialCalogeroOp1D] at h1 ⊢
    rw [iteratedDeriv_two_congr_nhds hev, iteratedDeriv_const_mul_field,
      twistedSuperposition_halfLineExtend_of_pos q φ hpos]
    have h1' : -iteratedDeriv 2 (halfLineExtend φ) X +
        ((1 / 4 : ℝ) * ω ^ 2 * X ^ 2 + C / X ^ 2) * φ X = E * φ X := by
      simpa only [halfLineExtend_of_pos φ hpos] using h1
    have hgoal : E * (φ X / Real.sqrt 2) = (1 / Real.sqrt 2) * (E * φ X) := by ring
    rw [hgoal]
    linear_combination (1 / Real.sqrt 2) * h1'

/-! ### 4. Asymmetric Barrier (`Eq. (8)`–`(11)`) and `Lemma 1` -/

/-- Two-parameter asymmetric 1D Calogero potential (`Eq. (8)`). -/
noncomputable def asymCalogeroPotential1D (ω ℓL ℓR : ℝ) (X : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ω ^ 2 * X ^ 2 +
    if X < 0 then calogeroCoupling ℓL / X ^ 2
    else if 0 < X then calogeroCoupling ℓR / X ^ 2
    else 0

/-- One-parameter maximally asymmetric potential `V(X, y)` with `ω = 2`, `ℓ_left = y`,
`ℓ_right = -y` (`Eq. (10)`–`(11)`, `Figure 1`). -/
noncomputable def maximalAsymPotential1D (y X : ℝ) : ℝ :=
  asymCalogeroPotential1D 2 y (-y) X

@[simp]
theorem maximalAsymPotential1D_of_neg {y X : ℝ} (hX : X < 0) :
    maximalAsymPotential1D y X = X ^ 2 + y * (y + 1) / X ^ 2 := by
  simp only [maximalAsymPotential1D, asymCalogeroPotential1D, ite_eq_left hX]
  rw [calogeroCoupling_def]; ring

@[simp]
theorem maximalAsymPotential1D_of_pos {y X : ℝ} (hX : 0 < X) :
    maximalAsymPotential1D y X = X ^ 2 + (y - 1) * y / X ^ 2 := by
  simp only [maximalAsymPotential1D, asymCalogeroPotential1D,
    ite_eq_right (not_lt.mpr hX.le), ite_eq_left hX]
  rw [calogeroCoupling_def]; ring

/-- Principal-branch effective angular momentum `max y (-y - 1) ≥ -1/2` (`Figure 2`). -/
def effLeftAngular (y : ℝ) : ℝ := max y (-y - 1)

/-- Principal-branch effective angular momentum `max (-y) (y - 1) ≥ -1/2` (`Figure 2`). -/
def effRightAngular (y : ℝ) : ℝ := max (-y) (y - 1)

theorem effLeftAngular_ge_neg_half (y : ℝ) : -(1 / 2 : ℝ) ≤ effLeftAngular y := by
  simp only [effLeftAngular, le_max_iff]
  rcases le_total y (-(1 / 2 : ℝ)) with h | h <;> [right; left] <;> linarith

theorem effRightAngular_ge_neg_half (y : ℝ) : -(1 / 2 : ℝ) ≤ effRightAngular y := by
  simp only [effRightAngular, le_max_iff]
  rcases le_total y (1 / 2 : ℝ) with h | h <;> [left; right] <;> linarith

@[simp]
theorem calogeroCoupling_effLeftAngular (y : ℝ) :
    calogeroCoupling (effLeftAngular y) = y * (y + 1) := by
  rw [calogeroCoupling_def]; simp only [effLeftAngular, max_def]; split_ifs <;> ring

@[simp]
theorem calogeroCoupling_effRightAngular (y : ℝ) :
    calogeroCoupling (effRightAngular y) = (y - 1) * y := by
  rw [calogeroCoupling_def]; simp only [effRightAngular, max_def]; split_ifs <;> ring

/-- Left-well bound-state sub-spectrum `{4 k + 2 effLeftAngular y + 3 | k : ℕ}` (`Figure 2`). -/
def leftSubspectrum (y : ℝ) : Set ℝ :=
  {E | ∃ k : ℕ, E = 4 * (k : ℝ) + 2 * effLeftAngular y + 3}

/-- Right-well bound-state sub-spectrum `{4 k + 2 effRightAngular y + 3 | k : ℕ}` (`Figure 2`). -/
def rightSubspectrum (y : ℝ) : Set ℝ :=
  {E | ∃ k : ℕ, E = 4 * (k : ℝ) + 2 * effRightAngular y + 3}

/-- Left-chamber (`W_{\{12\}} = (-∞, 0)`) eigenfunction for `maximalAsymPotential1D`. -/
noncomputable def leftChamberEigenfun (y : ℝ) (k : ℕ) (X : ℝ) : ℝ :=
  if X < 0 then radialOscillatorEigenfun 2 (effLeftAngular y) k (-X) else 0

/-- Right-chamber (`W_{\{21\}} = (0, ∞)`) eigenfunction for `maximalAsymPotential1D`. -/
noncomputable def rightChamberEigenfun (y : ℝ) (k : ℕ) (X : ℝ) : ℝ :=
  if 0 < X then radialOscillatorEigenfun 2 (effRightAngular y) k X else 0

private lemma effLeftAngular_sub_effRightAngular_bounds (y : ℝ) :
    (|y| ≥ 1 / 2 ∧ (effLeftAngular y - effRightAngular y = 1 ∨
      effLeftAngular y - effRightAngular y = -1)) ∨
    (y ≠ 0 ∧ effLeftAngular y - effRightAngular y = 2 * y ∧
      -1 < effLeftAngular y - effRightAngular y ∧ effLeftAngular y - effRightAngular y < 1) ∨
    y = 0 := by
  simp only [effLeftAngular, effRightAngular]
  rcases le_or_gt (1 / 2 : ℝ) y with h1 | h1
  · exact Or.inl ⟨by rw [abs_of_pos (by linarith)]; exact h1,
      Or.inl (by rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring)⟩
  · rcases lt_trichotomy y 0 with hneg | rfl | hpos
    · rcases le_or_gt y (-(1 / 2 : ℝ)) with h2 | h2
      · exact Or.inl ⟨by rw [abs_of_neg hneg]; linarith,
          Or.inr (by rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring)⟩
      · have hd : max y (-y - 1) - max (-y) (y - 1) = 2 * y := by
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        exact Or.inr (Or.inl ⟨hneg.ne, hd, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr rfl)
    · have hd : max y (-y - 1) - max (-y) (y - 1) = 2 * y := by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      exact Or.inr (Or.inl ⟨hpos.ne', hd, by linarith, by linarith⟩)

/-- **`Lemma 1`**: spectral unfolding for `y ≠ 0`, double degeneracy at
`y = 0`, equidistant spectrum `{2|y| + 1 + 2m | m : ℕ}` for `|y| > 1/2`, and single-chamber
support of left and right eigenfunctions. -/
theorem lemma_one_unfolding_and_chamber_support :
    (∀ {y : ℝ}, y ≠ 0 → Disjoint (leftSubspectrum y) (rightSubspectrum y)) ∧
    (leftSubspectrum 0 = rightSubspectrum 0) ∧
    (∀ {y : ℝ}, 1 / 2 < |y| →
      leftSubspectrum y ∪ rightSubspectrum y = {E | ∃ m : ℕ, E = 2 * |y| + 1 + 2 * (m : ℝ)}) ∧
    (∀ (y : ℝ) (k : ℕ),
      (∀ X ≠ 0, -iteratedDeriv 2 (leftChamberEigenfun y k) X +
        maximalAsymPotential1D y X * leftChamberEigenfun y k X =
          (4 * (k : ℝ) + 2 * effLeftAngular y + 3) * leftChamberEigenfun y k X) ∧
      (∀ X ∈ Set.Ioi (0 : ℝ), leftChamberEigenfun y k X = 0) ∧
      (|y| ≠ 1 / 2 → ∃ X ∈ Set.Iio (0 : ℝ), leftChamberEigenfun y k X ≠ 0)) ∧
    (∀ (y : ℝ) (k : ℕ),
      (∀ X ≠ 0, -iteratedDeriv 2 (rightChamberEigenfun y k) X +
        maximalAsymPotential1D y X * rightChamberEigenfun y k X =
          (4 * (k : ℝ) + 2 * effRightAngular y + 3) * rightChamberEigenfun y k X) ∧
      (∀ X ∈ Set.Iio (0 : ℝ), rightChamberEigenfun y k X = 0) ∧
      (|y| ≠ 1 / 2 → ∃ X ∈ Set.Ioi (0 : ℝ), rightChamberEigenfun y k X ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [Set.disjoint_left]; rintro E ⟨k₁, rfl⟩ ⟨k₂, hE⟩
    let z : ℤ := (k₂ : ℤ) - (k₁ : ℤ)
    have hdiff : effLeftAngular y - effRightAngular y = 2 * (z : ℝ) := by
      dsimp only [z]; push_cast; linarith
    rcases effLeftAngular_sub_effRightAngular_bounds y with
      ⟨_, hd | hd⟩ | ⟨_, h2y, hlo, hhi⟩ | rfl
    · have : (2 * z : ℤ) = 1 := by exact_mod_cast (show (2 * z : ℝ) = 1 by linarith)
      omega
    · have : (2 * z : ℤ) = -1 := by exact_mod_cast (show (2 * z : ℝ) = -1 by linarith)
      omega
    · have h1 : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
      have h2 : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
      have hz0 : z = 0 := by omega
      rw [hz0] at hdiff; norm_num at hdiff
      exact hy (by linarith)
    · exact hy rfl
  · ext E; simp [leftSubspectrum, rightSubspectrum, effLeftAngular, effRightAngular]
  · intro y hy
    rcases lt_or_gt_of_ne (by intro h0; simp [h0] at hy; linarith : y ≠ 0) with hneg | hpos
    · have habs : |y| = -y := abs_of_neg hneg
      have hL : effLeftAngular y = -y - 1 := max_eq_right (by linarith)
      have hR : effRightAngular y = -y := max_eq_left (by linarith)
      ext E
      simp only [Set.mem_union, leftSubspectrum, rightSubspectrum, Set.mem_ofPred_eq, hL, hR, habs]
      refine ⟨?_, ?_⟩
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;>
          [exact ⟨2 * k, by push_cast; ring⟩; exact ⟨2 * k + 1, by push_cast; ring⟩]
      · rintro ⟨m, rfl⟩; rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          [exact Or.inl ⟨k, by push_cast; ring⟩; exact Or.inr ⟨k, by push_cast; ring⟩]
    · have habs : |y| = y := abs_of_pos hpos
      have hL : effLeftAngular y = y := max_eq_left (by linarith)
      have hR : effRightAngular y = y - 1 := max_eq_right (by linarith)
      ext E
      simp only [Set.mem_union, leftSubspectrum, rightSubspectrum, Set.mem_ofPred_eq, hL, hR, habs]
      refine ⟨?_, ?_⟩
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;>
          [exact ⟨2 * k + 1, by push_cast; ring⟩; exact ⟨2 * k, by push_cast; ring⟩]
      · rintro ⟨m, rfl⟩; rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          [exact Or.inr ⟨k, by push_cast; ring⟩; exact Or.inl ⟨k, by push_cast; ring⟩]
  · intro y k
    have heq : leftChamberEigenfun y k =
        fun X => halfLineExtend (radialOscillatorEigenfun 2 (effLeftAngular y) k) (-X) := by
      ext X; simp only [leftChamberEigenfun, halfLineExtend, Left.neg_pos_iff]
    refine ⟨fun X hX => ?_,
      fun X hX => by simp [leftChamberEigenfun, not_lt.mpr (Set.mem_Ioi.mp hX).le], fun hhalf => ?_⟩
    · rw [heq]; dsimp only
      have h1 := radialCalogeroOp1D_reflect_halfLineExtend
        (fun r hr => radialCalogeroOp1D_two_radialOscillatorEigenfun (effLeftAngular y) k hr) hX
      rcases lt_or_gt_of_ne hX with hneg | hpos
      · rw [maximalAsymPotential1D_of_neg hneg, ← calogeroCoupling_effLeftAngular]
        simp only [radialCalogeroOp1D] at h1; linarith
      · have hzero_nb : ∀ᶠ t in 𝓝 X,
            halfLineExtend (radialOscillatorEigenfun 2 (effLeftAngular y) k) (-t) = 0 := by
          filter_upwards [Ioi_mem_nhds hpos] with t ht
          exact halfLineExtend_of_nonpos _ (by linarith [Set.mem_Ioi.mp ht])
        rw [halfLineExtend_of_nonpos _ (by linarith : -X ≤ 0),
          iteratedDeriv_two_eq_zero_of_eventually_zero hzero_nb]; ring
    · have hgt : -(1 / 2 : ℝ) < effLeftAngular y :=
        lt_of_le_of_ne (effLeftAngular_ge_neg_half y) fun heq_half => hhalf (by
          simp only [effLeftAngular, max_def] at heq_half
          split_ifs at heq_half <;> (rw [show y = -(1 / 2 : ℝ) by linarith]; norm_num))
      obtain ⟨r, hr, hnz⟩ := exists_pos_radialOscillatorEigenfun_ne_zero 2 hgt k
      have hr0 : 0 < r := hr
      exact ⟨-r, by simpa using hr0, by simp [leftChamberEigenfun, show -r < 0 by linarith, hnz]⟩
  · intro y k
    have heq : rightChamberEigenfun y k =
        halfLineExtend (radialOscillatorEigenfun 2 (effRightAngular y) k) := rfl
    refine ⟨fun X hX => ?_,
      fun X hX => by simp [rightChamberEigenfun, not_lt.mpr (Set.mem_Iio.mp hX).le],
      fun hhalf => ?_⟩
    · rw [heq]
      have h1 := radialCalogeroOp1D_halfLineExtend
        (fun r hr => radialCalogeroOp1D_two_radialOscillatorEigenfun (effRightAngular y) k hr) hX
      rcases lt_or_gt_of_ne hX with hneg | hpos
      · have hzero_nb : ∀ᶠ t in 𝓝 X,
            halfLineExtend (radialOscillatorEigenfun 2 (effRightAngular y) k) t = 0 := by
          filter_upwards [Iio_mem_nhds hneg] with t ht
          exact halfLineExtend_of_nonpos _ (Set.mem_Iio.mp ht).le
        rw [halfLineExtend_of_nonpos _ hneg.le,
          iteratedDeriv_two_eq_zero_of_eventually_zero hzero_nb]; ring
      · rw [maximalAsymPotential1D_of_pos hpos, ← calogeroCoupling_effRightAngular]
        simp only [radialCalogeroOp1D] at h1; linarith
    · have hgt : -(1 / 2 : ℝ) < effRightAngular y :=
        lt_of_le_of_ne (effRightAngular_ge_neg_half y) fun heq_half => hhalf (by
          simp only [effRightAngular, max_def] at heq_half
          split_ifs at heq_half <;> (rw [show y = 1 / 2 by linarith]; norm_num))
      obtain ⟨r, hr, hnz⟩ := exists_pos_radialOscillatorEigenfun_ne_zero 2 hgt k
      exact ⟨r, hr, by simp [rightChamberEigenfun, Set.mem_Ioi.mp hr, hnz]⟩

/-! ### 5. `Theorem 2`: Three-Parameter Two-Body Asymmetric Hamiltonian (`Eq. (12)`) -/

/-- Three-parameter two-body asymmetric Calogero-like differential operator
`H^{(2)}(ω, C_left, C_right)` (`Theorem 2`, `Eq. (12)`). -/
noncomputable def twoBodyAsymHamiltonianApply (ω C_left C_right : ℝ)
    (ψ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  if x 0 < x 1 then calogeroOperatorApply ω C_left ψ x
  else if x 1 < x 0 then calogeroOperatorApply ω C_right ψ x
  else -coordLaplacian ψ x

/-- Weyl-chamber coupling assignment `a ↦ if a 0 = 0 then C_left else C_right` on `S_2`. -/
def twoBodyCouplingMap (C_left C_right : ℝ) (a : Equiv.Perm (Fin 2)) : ℝ :=
  if a 0 = 0 then C_left else C_right

/-- Left-chamber (`W_{\{12\}}`) two-body eigenfunction supported on `x_0 < x_1`. -/
noncomputable def twoBodyLeftEigenfun (ω C_left : ℝ) (k : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if x 0 < x 1 then radialOscillatorEigenfun ω (angularParam C_left) k (-(jacobiTwo x).2) else 0

/-- Right-chamber (`W_{\{21\}}`) two-body eigenfunction supported on `x_1 < x_0`. -/
noncomputable def twoBodyRightEigenfun (ω C_right : ℝ) (k : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if x 1 < x 0 then radialOscillatorEigenfun ω (angularParam C_right) k ((jacobiTwo x).2) else 0

private lemma coordLaplacian_congr_nhds {ψ₁ ψ₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h : ψ₁ =ᶠ[𝓝 x] ψ₂) :
    coordLaplacian ψ₁ x = coordLaplacian ψ₂ x := by
  rw [coordLaplacian_two_expand, coordLaplacian_two_expand]
  congr 1 <;> refine iteratedDeriv_two_congr_nhds ((tendsto_pi_nhds.mpr fun j => ?_).eventually h)
  · fin_cases j <;> dsimp [Function.update] <;> [exact tendsto_id; exact tendsto_const_nhds]
  · fin_cases j <;> dsimp [Function.update] <;> [exact tendsto_const_nhds; exact tendsto_id]

private lemma coordLaplacian_zero_of_eventually_zero {ψ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, ψ y = 0) :
    coordLaplacian ψ x = 0 := by
  rw [coordLaplacian_congr_nhds (h : ψ =ᶠ[𝓝 x] fun _ => 0), coordLaplacian_two_expand]; simp

private lemma iteratedDeriv_two_comp_linear {g g' : ℝ → ℝ} {g'' a b t₀ : ℝ}
    (hg : ∀ᶠ u in 𝓝 (a * t₀ + b), HasDerivAt g (g' u) u)
    (hg' : HasDerivAt g' g'' (a * t₀ + b)) :
    iteratedDeriv 2 (fun t => g (a * t + b)) t₀ = a ^ 2 * g'' := by
  refine iteratedDeriv_two_eq_of_eventually (f' := fun t => a * g' (a * t + b)) ?_ ?_
  · have hcont : Continuous fun t => a * t + b := by fun_prop
    filter_upwards [hcont.continuousAt.tendsto.eventually hg] with t ht
    simpa [Function.comp_def, mul_comm] using ht.comp t ((hasDerivAt_const_mul a).add_const b)
  · have hd := (hg'.comp t₀ ((hasDerivAt_const_mul a).add_const b)).const_mul a
    refine hd.congr_deriv ?_; ring

private lemma coordLaplacian_comp_jacobiTwo_snd {g g' : ℝ → ℝ} {g'' : ℝ} {x : Fin 2 → ℝ}
    (hg : ∀ᶠ u in 𝓝 (jacobiTwo x).2, HasDerivAt g (g' u) u)
    (hg' : HasDerivAt g' g'' (jacobiTwo x).2) :
    coordLaplacian (fun y => g (jacobiTwo y).2) x = g'' := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc2 : c ^ 2 = 1 / 2 := by simp only [c, one_div, inv_pow, sq_sqrt_two]
  have ha0 : c * x 0 + -(x 1 / Real.sqrt 2) = (jacobiTwo x).2 := by simp [c, jacobiTwo_snd]; ring
  have ha1 : -c * x 1 + x 0 / Real.sqrt 2 = (jacobiTwo x).2 := by simp [c, jacobiTwo_snd]; ring
  have h0 : (fun t => g (jacobiTwo (Function.update x 0 t)).2) =
      fun t => g (c * t + -(x 1 / Real.sqrt 2)) := by
    ext t; simp [jacobiTwo_snd, Function.update_self, c]; ring_nf
  have h1 : (fun t => g (jacobiTwo (Function.update x 1 t)).2) =
      fun t => g (-c * t + x 0 / Real.sqrt 2) := by
    ext t; simp [jacobiTwo_snd, Function.update_self, c]; ring_nf
  rw [coordLaplacian_two_expand, h0, h1,
    iteratedDeriv_two_comp_linear (ha0.symm ▸ hg) (ha0.symm ▸ hg'),
    iteratedDeriv_two_comp_linear (ha1.symm ▸ hg) (ha1.symm ▸ hg'),
    show (-c) ^ 2 = 1 / 2 by rw [neg_sq, hc2], hc2]; ring

private lemma coordLaplacian_chamber_radial (ω ℓ : ℝ) (k : ℕ) {s : ℝ} (hs : s ^ 2 = 1)
    {x : Fin 2 → ℝ} (hpos : 0 < s * (jacobiTwo x).2) :
    coordLaplacian (fun y => radialOscillatorEigenfun ω ℓ k (s * (jacobiTwo y).2)) x =
      ((1 / 4 : ℝ) * ω ^ 2 * (jacobiTwo x).2 ^ 2 + calogeroCoupling ℓ / (jacobiTwo x).2 ^ 2 -
        ω * (2 * (k : ℝ) + ℓ + 3 / 2)) *
          radialOscillatorEigenfun ω ℓ k (s * (jacobiTwo x).2) := by
  have h1 := coordLaplacian_comp_jacobiTwo_snd (x := x)
    (g := fun u => radialOscillatorEigenfun ω ℓ k (s * u))
    (g' := fun u => s * radialOscillatorEigenfunDeriv ω ℓ k (s * u))
    (g'' := s * (((1 / 4 : ℝ) * ω ^ 2 * (s * (jacobiTwo x).2) ^ 2 +
      calogeroCoupling ℓ / (s * (jacobiTwo x).2) ^ 2 - ω * (2 * (k : ℝ) + ℓ + 3 / 2)) *
        radialOscillatorEigenfun ω ℓ k (s * (jacobiTwo x).2) * s))
    (by have hcont : Continuous fun u => s * u := by fun_prop
        filter_upwards [hcont.continuousAt.tendsto.eventually (Ioi_mem_nhds hpos)] with u hu
        exact (((hasDerivAt_radialOscillatorEigenfun ω ℓ k (Set.mem_Ioi.mp hu)).comp u
          (hasDerivAt_const_mul s)).congr_deriv (by ring)))
    (((hasDerivAt_radialOscillatorEigenfun_deriv ω ℓ k hpos).comp (jacobiTwo x).2
      (hasDerivAt_const_mul s)).const_mul s)
  have hsq : (s * (jacobiTwo x).2) ^ 2 = (jacobiTwo x).2 ^ 2 := by
    calc (s * (jacobiTwo x).2) ^ 2 = s ^ 2 * (jacobiTwo x).2 ^ 2 := by ring
      _ = (jacobiTwo x).2 ^ 2 := by rw [hs, one_mul]
  rw [h1, hsq]
  linear_combination (((1 / 4 : ℝ) * ω ^ 2 * (jacobiTwo x).2 ^ 2 +
    calogeroCoupling ℓ / (jacobiTwo x).2 ^ 2 - ω * (2 * (k : ℝ) + ℓ + 3 / 2)) *
      radialOscillatorEigenfun ω ℓ k (s * (jacobiTwo x).2)) * hs

/-- Agreement of `twoBodyAsymHamiltonianApply` with `asymmetricCalogeroOperatorApply` on
`ℝ^2 \ {x_0 = x_1}`. -/
theorem twoBodyAsymHamiltonianApply_eq_asymmetricCalogeroOperatorApply
    (ω C_left C_right : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) {x : Fin 2 → ℝ} (hx : x ∉ collisionLocus 2) :
    twoBodyAsymHamiltonianApply ω C_left C_right ψ x =
      asymmetricCalogeroOperatorApply ω (twoBodyCouplingMap C_left C_right) ψ x := by
  rcases lt_or_gt_of_ne (mt (mem_collisionLocus_two_iff_jacobiTwo_snd_eq_zero x).mpr hx) with
    hneg | hpos
  · have hch := (jacobiTwo_snd_lt_zero_iff_mem_openWeylChamber_refl x).mp hneg
    have h01 : x 0 < x 1 := by simpa using hch 0 1 (by decide)
    rw [asymmetricCalogeroOperatorApply_eq_on_chamber ω _ ψ hch]
    simp [twoBodyAsymHamiltonianApply, twoBodyCouplingMap, h01]
  · have hch := (zero_lt_jacobiTwo_snd_iff_mem_openWeylChamber_swap x).mp hpos
    have h10 : x 1 < x 0 := by simpa using hch 0 1 (by decide)
    rw [asymmetricCalogeroOperatorApply_eq_on_chamber ω _ ψ hch]
    simp [twoBodyAsymHamiltonianApply, twoBodyCouplingMap, h10, not_lt.mpr h10.le]

/-- Left-chamber (`W_{\{12\}}`) eigenfunctions solve the two-body asymmetric Hamiltonian on
`ℝ^2 \ {x_0 = x_1}`. -/
theorem twoBodyLeftEigenfun_eigeneq (ω C_left C_right : ℝ) (hCL : -(1 / 4 : ℝ) < C_left)
    (k : ℕ) {x : Fin 2 → ℝ} (hx : x ∉ collisionLocus 2) :
    twoBodyAsymHamiltonianApply ω C_left C_right (twoBodyLeftEigenfun ω C_left k) x =
      ((ω / 2) * (4 * (k : ℝ) + 2 * angularParam C_left + 3)) *
        twoBodyLeftEigenfun ω C_left k x := by
  let ℓL := angularParam C_left
  have hCL_eq : calogeroCoupling ℓL = C_left := calogeroCoupling_angularParam hCL.le
  rcases lt_or_gt_of_ne (mt (mem_collisionLocus_two_iff_jacobiTwo_snd_eq_zero x).mpr hx) with
    hneg | hpos
  · have hch := (jacobiTwo_snd_lt_zero_iff_mem_openWeylChamber_refl x).mp hneg
    have h01 : x 0 < x 1 := by simpa using hch 0 1 (by decide)
    have hagree : twoBodyLeftEigenfun ω C_left k =ᶠ[𝓝 x]
        fun y => radialOscillatorEigenfun ω ℓL k ((-1) * (jacobiTwo y).2) := by
      filter_upwards [(isOpen_openWeylChamber (Equiv.refl (Fin 2))).mem_nhds hch] with y hy
      have hy01 : y 0 < y 1 := by simpa using hy 0 1 (by decide)
      simp only [twoBodyLeftEigenfun, ite_eq_left hy01, neg_one_mul]; rfl
    have hlap := (coordLaplacian_congr_nhds hagree).trans
      (coordLaplacian_chamber_radial ω ℓL k (s := -1) (by norm_num) (by linarith))
    rw [hCL_eq, neg_one_mul] at hlap
    change (if x 0 < x 1 then -coordLaplacian (twoBodyLeftEigenfun ω C_left k) x +
      symmetricCalogeroPotential ω C_left x * twoBodyLeftEigenfun ω C_left k x else _) = _
    rw [ite_eq_left h01, hlap, symmetricCalogeroPotential_two_eq]
    simp only [twoBodyLeftEigenfun, ite_eq_left h01]; dsimp only [ℓL]; ring
  · have hch := (zero_lt_jacobiTwo_snd_iff_mem_openWeylChamber_swap x).mp hpos
    have h10 : x 1 < x 0 := by simpa using hch 0 1 (by decide)
    have hvan : ∀ᶠ y in 𝓝 x, twoBodyLeftEigenfun ω C_left k y = 0 := by
      filter_upwards [(isOpen_openWeylChamber (Equiv.swap (0 : Fin 2) 1)).mem_nhds hch] with y hy
      have hy10 : y 1 < y 0 := by simpa using hy 0 1 (by decide)
      simp only [twoBodyLeftEigenfun, ite_eq_right (not_lt.mpr hy10.le)]
    have hlap0 := coordLaplacian_zero_of_eventually_zero hvan
    change (if x 0 < x 1 then _ else if x 1 < x 0 then
      -coordLaplacian (twoBodyLeftEigenfun ω C_left k) x +
        symmetricCalogeroPotential ω C_right x * twoBodyLeftEigenfun ω C_left k x else _) = _
    simp only [ite_eq_right (not_lt.mpr h10.le), ite_eq_left h10, twoBodyLeftEigenfun, hlap0]; ring

/-- Right-chamber (`W_{\{21\}}`) eigenfunctions solve the two-body asymmetric Hamiltonian on
`ℝ^2 \ {x_0 = x_1}`. -/
theorem twoBodyRightEigenfun_eigeneq (ω C_left C_right : ℝ) (hCR : -(1 / 4 : ℝ) < C_right)
    (k : ℕ) {x : Fin 2 → ℝ} (hx : x ∉ collisionLocus 2) :
    twoBodyAsymHamiltonianApply ω C_left C_right (twoBodyRightEigenfun ω C_right k) x =
      ((ω / 2) * (4 * (k : ℝ) + 2 * angularParam C_right + 3)) *
        twoBodyRightEigenfun ω C_right k x := by
  let ℓR := angularParam C_right
  have hCR_eq : calogeroCoupling ℓR = C_right := calogeroCoupling_angularParam hCR.le
  rcases lt_or_gt_of_ne (mt (mem_collisionLocus_two_iff_jacobiTwo_snd_eq_zero x).mpr hx) with
    hneg | hpos
  · have hch := (jacobiTwo_snd_lt_zero_iff_mem_openWeylChamber_refl x).mp hneg
    have h01 : x 0 < x 1 := by simpa using hch 0 1 (by decide)
    have hvan : ∀ᶠ y in 𝓝 x, twoBodyRightEigenfun ω C_right k y = 0 := by
      filter_upwards [(isOpen_openWeylChamber (Equiv.refl (Fin 2))).mem_nhds hch] with y hy
      have hy01 : y 0 < y 1 := by simpa using hy 0 1 (by decide)
      simp only [twoBodyRightEigenfun, ite_eq_right (not_lt.mpr hy01.le)]
    have hlap0 := coordLaplacian_zero_of_eventually_zero hvan
    change (if x 0 < x 1 then -coordLaplacian (twoBodyRightEigenfun ω C_right k) x +
      symmetricCalogeroPotential ω C_left x * twoBodyRightEigenfun ω C_right k x else _) = _
    simp only [ite_eq_left h01, twoBodyRightEigenfun, ite_eq_right (not_lt.mpr h01.le), hlap0]; ring
  · have hch := (zero_lt_jacobiTwo_snd_iff_mem_openWeylChamber_swap x).mp hpos
    have h10 : x 1 < x 0 := by simpa using hch 0 1 (by decide)
    have hagree : twoBodyRightEigenfun ω C_right k =ᶠ[𝓝 x]
        fun y => radialOscillatorEigenfun ω ℓR k (1 * (jacobiTwo y).2) := by
      filter_upwards [(isOpen_openWeylChamber (Equiv.swap (0 : Fin 2) 1)).mem_nhds hch] with y hy
      have hy10 : y 1 < y 0 := by simpa using hy 0 1 (by decide)
      simp only [twoBodyRightEigenfun, ite_eq_left hy10, one_mul]; rfl
    have hlap := (coordLaplacian_congr_nhds hagree).trans
      (coordLaplacian_chamber_radial ω ℓR k (s := 1) (by norm_num) (by linarith))
    rw [hCR_eq, one_mul] at hlap
    change (if x 0 < x 1 then _ else if x 1 < x 0 then
      -coordLaplacian (twoBodyRightEigenfun ω C_right k) x +
        symmetricCalogeroPotential ω C_right x * twoBodyRightEigenfun ω C_right k x else _) = _
    rw [ite_eq_right (not_lt.mpr h10.le), ite_eq_left h10, hlap,
      symmetricCalogeroPotential_two_eq]
    simp only [twoBodyRightEigenfun, ite_eq_left h10]; dsimp only [ℓR]; ring

/-- **`Theorem 2` (`\label{preteor}`, `Eq. (12)`)**: Weyl-chamber formulation, Jacobi separation,
and exact single-chamber bound-state eigenfunctions and spectra of
`H^{(2)}(ω, C_left, C_right)`. -/
theorem theorem_two_twoBody_asymmetric_hamiltonian (ω C_left C_right : ℝ) :
    (∀ (ψ : (Fin 2 → ℝ) → ℝ) {x : Fin 2 → ℝ}, x ∉ collisionLocus 2 →
      twoBodyAsymHamiltonianApply ω C_left C_right ψ x =
        asymmetricCalogeroOperatorApply ω (twoBodyCouplingMap C_left C_right) ψ x) ∧
    (∀ {Φ φ : ℝ → ℝ}, ContDiff ℝ 2 Φ → ContDiff ℝ 2 φ →
      (∀ R : ℝ, iteratedDeriv 2 Φ R = 0) →
      ∀ {x : Fin 2 → ℝ},
        ((jacobiTwo x).2 < 0 →
          twoBodyAsymHamiltonianApply ω C_left C_right
            (fun y => Φ (jacobiTwo y).1 * φ (jacobiTwo y).2) x =
            Φ (jacobiTwo x).1 * radialCalogeroOp1D ω C_left φ (jacobiTwo x).2) ∧
        (0 < (jacobiTwo x).2 →
          twoBodyAsymHamiltonianApply ω C_left C_right
            (fun y => Φ (jacobiTwo y).1 * φ (jacobiTwo y).2) x =
            Φ (jacobiTwo x).1 * radialCalogeroOp1D ω C_right φ (jacobiTwo x).2)) ∧
    (-(1 / 4 : ℝ) < C_left → -(1 / 4 : ℝ) < C_right → ∀ k : ℕ,
      (∀ {x : Fin 2 → ℝ}, x ∉ collisionLocus 2 →
        twoBodyAsymHamiltonianApply ω C_left C_right (twoBodyLeftEigenfun ω C_left k) x =
          ((ω / 2) * (4 * (k : ℝ) + 2 * angularParam C_left + 3)) *
            twoBodyLeftEigenfun ω C_left k x) ∧
      (∀ {x : Fin 2 → ℝ}, x ∉ collisionLocus 2 →
        twoBodyAsymHamiltonianApply ω C_left C_right (twoBodyRightEigenfun ω C_right k) x =
          ((ω / 2) * (4 * (k : ℝ) + 2 * angularParam C_right + 3)) *
            twoBodyRightEigenfun ω C_right k x) ∧
      (∀ x ∈ openWeylChamber (Equiv.swap (0 : Fin 2) 1),
        twoBodyLeftEigenfun ω C_left k x = 0) ∧
      (∀ x ∈ openWeylChamber (Equiv.refl (Fin 2)),
        twoBodyRightEigenfun ω C_right k x = 0) ∧
      (∃ x ∈ openWeylChamber (Equiv.refl (Fin 2)),
        twoBodyLeftEigenfun ω C_left k x ≠ 0) ∧
      (∃ x ∈ openWeylChamber (Equiv.swap (0 : Fin 2) 1),
        twoBodyRightEigenfun ω C_right k x ≠ 0)) := by
  refine ⟨fun ψ {x} hx => twoBodyAsymHamiltonianApply_eq_asymmetricCalogeroOperatorApply
    ω C_left C_right ψ hx, ?_, ?_⟩
  · intro Φ φ hΦ hφ hΦ_lin x
    refine ⟨fun hneg => ?_, fun hpos => ?_⟩
    · have h01 : x 0 < x 1 := by
        simpa using ((jacobiTwo_snd_lt_zero_iff_mem_openWeylChamber_refl x).mp hneg) 0 1 (by decide)
      simp only [twoBodyAsymHamiltonianApply, ite_eq_left h01]
      exact calogeroOperatorApply_jacobiTwo_mul hΦ hφ hΦ_lin x
    · have h10 : x 1 < x 0 := by
        simpa using ((zero_lt_jacobiTwo_snd_iff_mem_openWeylChamber_swap x).mp hpos) 0 1 (by decide)
      simp only [twoBodyAsymHamiltonianApply, ite_eq_right (not_lt.mpr h10.le), ite_eq_left h10]
      exact calogeroOperatorApply_jacobiTwo_mul hΦ hφ hΦ_lin x
  · intro hCL hCR k
    refine ⟨fun hx => twoBodyLeftEigenfun_eigeneq ω C_left C_right hCL k hx,
      fun hx => twoBodyRightEigenfun_eigeneq ω C_left C_right hCR k hx,
      fun x hx => by have h10 : x 1 < x 0 := by simpa using hx 0 1 (by decide)
                     simp only [twoBodyLeftEigenfun, ite_eq_right (not_lt.mpr h10.le)],
      fun x hx => by have h01 : x 0 < x 1 := by simpa using hx 0 1 (by decide)
                     simp only [twoBodyRightEigenfun, ite_eq_right (not_lt.mpr h01.le)],
      ?_, ?_⟩
    · obtain ⟨r, hr, hnz⟩ :=
        exists_pos_radialOscillatorEigenfun_ne_zero ω (angularParam_gt_neg_half hCL) k
      have hr0 : 0 < r := hr
      have hch : invJacobiTwo 0 (-r) ∈ openWeylChamber (Equiv.refl (Fin 2)) := by
        rw [← jacobiTwo_snd_lt_zero_iff_mem_openWeylChamber_refl]; simp [hr0]
      have h01 : invJacobiTwo 0 (-r) 0 < invJacobiTwo 0 (-r) 1 := by simpa using hch 0 1 (by decide)
      refine ⟨invJacobiTwo 0 (-r), hch, ?_⟩
      rw [twoBodyLeftEigenfun, ite_eq_left h01]; simpa using hnz
    · obtain ⟨r, hr, hnz⟩ :=
        exists_pos_radialOscillatorEigenfun_ne_zero ω (angularParam_gt_neg_half hCR) k
      have hr0 : 0 < r := hr
      have hch : invJacobiTwo 0 r ∈ openWeylChamber (Equiv.swap (0 : Fin 2) 1) := by
        rw [← zero_lt_jacobiTwo_snd_iff_mem_openWeylChamber_swap]; simp [hr0]
      have h10 : invJacobiTwo 0 r 1 < invJacobiTwo 0 r 0 := by simpa using hch 0 1 (by decide)
      refine ⟨invJacobiTwo 0 r, hch, ?_⟩
      rw [twoBodyRightEigenfun, ite_eq_left h10]; simpa using hnz

/-! ### 6. Appendix: Ishkhanyan–Krainov Conditionally Exactly Solvable Special Case
(`Eq. (23)`–`(24)`) -/

/-- Effective spatially asymmetric Schrödinger potential `V^{(IK)}(x)` arising from the
Ishkhanyan–Krainov conditionally exactly solvable Dirac reduction (`Appendix`). -/
noncomputable def ishkhanyanKrainovPotential (v ℓ x : ℝ) : ℝ :=
  if x < 0 then (x ^ 2) ^ (1 / 3 : ℝ) + calogeroCoupling ℓ / x ^ 2
  else if 0 < x then (x ^ 2) ^ (1 / 3 : ℝ) + v / (x ^ 2) ^ (1 / 3 : ℝ) +
    calogeroCoupling (-ℓ) / x ^ 2
  else 0

theorem ishkhanyanKrainovPotential_def (v ℓ : ℝ) :
    ishkhanyanKrainovPotential v ℓ = fun x =>
      if x < 0 then (x ^ 2) ^ (1 / 3 : ℝ) + calogeroCoupling ℓ / x ^ 2
      else if 0 < x then (x ^ 2) ^ (1 / 3 : ℝ) + v / (x ^ 2) ^ (1 / 3 : ℝ) +
        calogeroCoupling (-ℓ) / x ^ 2
      else 0 := by
  funext x; simp [ishkhanyanKrainovPotential]

@[simp]
theorem ishkhanyanKrainovPotential_of_neg {v ℓ x : ℝ} (hx : x < 0) :
    ishkhanyanKrainovPotential v ℓ x = (x ^ 2) ^ (1 / 3 : ℝ) + calogeroCoupling ℓ / x ^ 2 := by
  simp [ishkhanyanKrainovPotential, hx]

@[simp]
theorem ishkhanyanKrainovPotential_of_pos {v ℓ x : ℝ} (hx : 0 < x) :
    ishkhanyanKrainovPotential v ℓ x =
      (x ^ 2) ^ (1 / 3 : ℝ) + v / (x ^ 2) ^ (1 / 3 : ℝ) + calogeroCoupling (-ℓ) / x ^ 2 := by
  simp [ishkhanyanKrainovPotential, not_lt.mpr hx.le, hx]

@[simp]
theorem ishkhanyanKrainovPotential_zero (v ℓ : ℝ) :
    ishkhanyanKrainovPotential v ℓ 0 = 0 := by
  simp [ishkhanyanKrainovPotential]

/-- For `ℓ ∈ (0, 1)`, the left centrifugal barrier `u_Left^{(IK)} = ℓ(ℓ + 1)` in
`ishkhanyanKrainovPotential` is strictly repulsive (`> 0`), while the right centrifugal
singularity `u_Right^{(IK)} = -ℓ(-ℓ + 1)` is strictly attractive (`< 0`). -/
theorem ishkhanyanKrainovPotential_barrier_signs {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    0 < calogeroCoupling ℓ ∧ calogeroCoupling (-ℓ) < 0 := by
  rw [calogeroCoupling_def, calogeroCoupling_def]
  exact ⟨mul_pos hℓ0 (by linarith), mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩

/-- Exact match between the Ishkhanyan–Krainov conditionally exactly solvable Dirac couplings
`7 ℏ^2 / (72 m)` and `-5 ℏ^2 / (72 m)` in units `ℏ = 2m = 1` (`ℏ = 1` and `2m = 1`) and the
maximally asymmetric barrier (`Eq. (10)`–`(11)`) at `y = 1/6` (`Appendix`, `Eq. (23)`–`(24)`). -/
theorem ishkhanyan_krainov_ces_match {ℏ m : ℝ} (hℏ : ℏ = 1) (hm : 2 * m = 1) :
    7 * ℏ ^ 2 / (72 * m) = 7 / 36 ∧
    (7 / 36 : ℝ) = calogeroCoupling (1 / 6) ∧
    -5 * ℏ ^ 2 / (72 * m) = -5 / 36 ∧
    (-5 / 36 : ℝ) = calogeroCoupling (-(1 / 6)) := by
  have hm' : m = 1 / 2 := by linarith
  rw [hℏ, hm']
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩ <;> (rw [calogeroCoupling_def]; norm_num)

end Papers.arxiv_2312_13667
