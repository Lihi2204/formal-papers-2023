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
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Papers.arxiv_2308_05682.ConnectedDensityBridge
import Papers.arxiv_2308_05682.ZeroDimAndTwoChannel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Zero-Dimensional Specialization and Non-Vacuity Witness for the Connected Bridge

Specialization of the Section 2.2 connected eigenvalue density bridge
(`connectedDensity_slit_bridge`) to the zero-dimensional order parameter function
$\mathcal{F}^{(0d)}(\lambda, x) = e^{-y(x - \lambda)}$ for arbitrary channel count $M \ge 1$,
explicit $M = 1, 2$ closed-form identifications with `densityZeroDimOneChannel` and
`densityZeroDimTwoChannel`, and a concrete joint non-vacuity witness at $(M, y, \gamma_0) =
(2, 1, 1)$ proving strict positivity of the paired integral.

## Main declarations

- `connectedDensity_slit_bridge_zeroDim`: specializes `connectedDensity_slit_bridge` to
  `opfZeroDim y` for arbitrary $M \ge 1$.
- `connectedDensity_slit_bridge_zeroDimOneChannel`: identifies the $M = 1$ slit-jump
  Fourier-inverted connected density integral with `densityZeroDimOneChannel y γ₀`.
- `connectedDensity_slit_bridge_zeroDimTwoChannel`: identifies the $M = 2$ slit-jump
  Fourier-inverted connected density integral with `densityZeroDimTwoChannel y γ₀`.
- `connectedDensity_slit_bridge_witness`: concrete joint non-vacuity witness at $M = 2$, $y = 1$,
  $\gamma_0 = 1$ using a smooth bump function supported in $[1/2, 3/2]$, verifying all bridge
  hypotheses and proving strict positivity of the resulting density pairing.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 258–348 and 435–444, Eqs. `\ref{denKcontFINA}`, `\ref{singlechan0d}`,
  and `\ref{2chan0dequiv}`).
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Interval

private lemma iteratedDeriv_opfZeroDim (y lam : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (opfZeroDim y lam) x = (-y) ^ k * Real.exp (-y * (x - lam)) := by
  have hfn : opfZeroDim y lam = fun t ↦ Real.exp (-y * (t - lam)) :=
    funext fun t ↦ opfZeroDim_def y lam t
  rw [hfn]
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t ↦ Real.exp (-y * (t - lam))) =
      fun t ↦ (-y) ^ k * Real.exp (-y * (t - lam)) from funext ih]
    have hm : HasDerivAt (fun t : ℝ ↦ -y * (t - lam)) (-y) x := by
      simpa using ((hasDerivAt_id x).sub_const lam).const_mul (-y)
    have he : HasDerivAt (fun t : ℝ ↦ (-y) ^ k * Real.exp (-y * (t - lam)))
        ((-y) ^ k * (Real.exp (-y * (x - lam)) * (-y))) x := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_exp (-y * (x - lam))).comp x hm).const_mul ((-y) ^ k)
    rw [he.deriv]
    ring

private lemma opfZeroDim_contDiffOn (M : ℕ) (y lam : ℝ) :
    ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (opfZeroDim y lam) (Set.Ioi 1) := by
  have hfn : opfZeroDim y lam = fun t ↦ Real.exp (-y * (t - lam)) :=
    funext fun t ↦ opfZeroDim_def y lam t
  rw [hfn]
  exact (by fun_prop : ContDiff ℝ ((M + 1 : ℕ) : WithTop ℕ∞) _).contDiffOn

private lemma opfZeroDim_joint_continuousOn (y : ℝ) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (opfZeroDim y p.1) p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) := by
  have hfn : (fun p : ℝ × ℝ ↦ iteratedDeriv k (opfZeroDim y p.1) p.2) =
      fun p ↦ (-y) ^ k * Real.exp (-y * (p.2 - p.1)) :=
    funext fun p ↦ iteratedDeriv_opfZeroDim y p.1 k p.2
  rw [hfn]
  exact (by fun_prop : Continuous _).continuousOn

/-- Paired distributional slit-jump and inverse $k$-Fourier transform of `phiKernel` tested
against $\chi(v)\psi(u)$ as a function of $\lambda_1$. -/
noncomputable def slitJumpFourierPair (γ₀ : ℝ) (ψ χ : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
    ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
      ∫ v in Set.Ioi (0 : ℝ),
        (phiKernel γ₀ t k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
          phiKernel γ₀ t k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (χ v : ℂ))) *
      ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (ψ r : ℂ)

/-- Unfolding lemma for `slitJumpFourierPair`. -/
theorem slitJumpFourierPair_def (γ₀ : ℝ) (ψ χ : ℝ → ℝ) (t : ℝ) :
    slitJumpFourierPair γ₀ ψ χ t =
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel γ₀ t k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ₀ t k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (χ v : ℂ))) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (ψ r : ℂ) := by
  unfold slitJumpFourierPair
  rfl

private lemma pairedIntegral_congr_away {γ₀ : ℝ} {ψ χ : ℝ → ℝ}
    (havoid : ¬((0 : ℝ) ∈ tsupport ψ ∧ γ₀ ∈ tsupport χ)) {f g : ℝ → ℝ → ℝ}
    (hfg : ∀ u v : ℝ, 0 < v → (u ≠ 0 ∨ v ≠ γ₀) → f u v = g u v) :
    (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, f u v * (ψ u * χ v)) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, g u v * (ψ u * χ v) := by
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  by_cases huv : u = 0 ∧ v = γ₀
  · have hnot : ¬(u ∈ tsupport ψ ∧ v ∈ tsupport χ) := fun h ↦
      havoid ⟨huv.1 ▸ h.1, huv.2 ▸ h.2⟩
    rcases not_and_or.mp hnot with hu | hv'
    · simp [image_eq_zero_of_notMem_tsupport hu]
    · simp [image_eq_zero_of_notMem_tsupport hv']
  · rw [hfg u v hv (not_and_or.mp huv)]

/-- Specialization of `connectedDensity_slit_bridge` to the zero-dimensional order parameter
function $\mathcal{F}^{(0d)}(\lambda, x) = e^{-y(x - \lambda)}$ for arbitrary $M \ge 1$. -/
theorem connectedDensity_slit_bridge_zeroDim {M : ℕ} (hM : 1 ≤ M) (y : ℝ) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) {ψ χ : ℝ → ℝ}
    (hψ_cont : ContDiff ℝ ((max 4 (M + 1) : ℕ) : WithTop ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hχ_cont : ContDiff ℝ ((max 2 (M + 1) : ℕ) : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Set.Ioi 0)
    (havoid : ¬((0 : ℝ) ∈ tsupport ψ ∧ γ₀ ∈ tsupport χ)) :
    (∀ (lam : ℝ) {lam1 : ℝ}, 1 < lam1 → ∀ (k : ℝ) {q : ℝ}, 0 < q →
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          (sigmaConnectedKernel (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p q : ℂ)) =
        -((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ l ∈ Finset.Icc 1 M,
          ((Nat.choose M l : ℝ) : ℂ) *
            (((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ) : ℝ) : ℂ) *
            iteratedDeriv (l - 1) (fun t ↦ phiKernel γ₀ t k (q : ℂ)) lam1) ∧
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 M,
        (((opfZeroDim y lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) (slitJumpFourierPair γ₀ ψ χ) lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        connectedDensityPreSum M (opfZeroDim y) γ₀ u v * (ψ u * χ v) : ℝ) : ℂ) ∧
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 M,
        (((opfZeroDim y lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) (slitJumpFourierPair γ₀ ψ χ) lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        connectedDensity M (opfZeroDim y) γ₀ u v * (ψ u * χ v) : ℝ) : ℂ) := by
  have hbridge := connectedDensity_slit_bridge hM hγ₀
    (fun lam _ ↦ opfZeroDim_contDiffOn M y lam)
    (fun k _ ↦ opfZeroDim_joint_continuousOn y k)
    hψ_cont hψ_supp hχ_cont hχ_supp hχ_pos havoid
  have hfn : slitJumpFourierPair γ₀ ψ χ = fun t ↦
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel γ₀ t k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ₀ t k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (χ v : ℂ))) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (ψ r : ℂ) :=
    funext fun t ↦ slitJumpFourierPair_def γ₀ ψ χ t
  simpa only [← hfn] using hbridge

/-- Specialization of `connectedDensity_slit_bridge_zeroDim` for $M = 1$, identifying the paired
connected density integral with `densityZeroDimOneChannel y γ₀` (Eq. `\ref{singlechan0d}`). -/
theorem connectedDensity_slit_bridge_zeroDimOneChannel (y : ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {ψ χ : ℝ → ℝ}
    (hψ_cont : ContDiff ℝ ((max 4 (1 + 1) : ℕ) : WithTop ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hχ_cont : ContDiff ℝ ((max 2 (1 + 1) : ℕ) : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Set.Ioi 0)
    (havoid : ¬((0 : ℝ) ∈ tsupport ψ ∧ γ₀ ∈ tsupport χ)) :
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 1,
        (((opfZeroDim y lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose 1 l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) (slitJumpFourierPair γ₀ ψ χ) lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        densityZeroDimOneChannel y γ₀ u v * (ψ u * χ v) : ℝ) : ℂ) := by
  rw [(connectedDensity_slit_bridge_zeroDim le_rfl y hγ₀ hψ_cont hψ_supp
    hχ_cont hχ_supp hχ_pos havoid).2.2]
  congr 1
  exact pairedIntegral_congr_away havoid fun u v hv huv ↦
    connectedDensity_zeroDimOneChannel y hγ₀ hv huv

/-- Specialization of `connectedDensity_slit_bridge_zeroDim` for $M = 2$, identifying the paired
connected density integral with `densityZeroDimTwoChannel y γ₀` (Eq. `\ref{2chan0dequiv}`). -/
theorem connectedDensity_slit_bridge_zeroDimTwoChannel (y : ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {ψ χ : ℝ → ℝ}
    (hψ_cont : ContDiff ℝ ((max 4 (2 + 1) : ℕ) : WithTop ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hχ_cont : ContDiff ℝ ((max 2 (2 + 1) : ℕ) : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Set.Ioi 0)
    (havoid : ¬((0 : ℝ) ∈ tsupport ψ ∧ γ₀ ∈ tsupport χ)) :
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 2,
        (((opfZeroDim y lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose 2 l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) (slitJumpFourierPair γ₀ ψ χ) lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        densityZeroDimTwoChannel y γ₀ u v * (ψ u * χ v) : ℝ) : ℂ) := by
  rw [(connectedDensity_slit_bridge_zeroDim (by omega : 1 ≤ 2) y hγ₀ hψ_cont hψ_supp
    hχ_cont hχ_supp hχ_pos havoid).2.2]
  congr 1
  exact pairedIntegral_congr_away havoid fun u v hv huv ↦
    connectedDensity_zeroDimTwoChannel y hγ₀ hv huv

private lemma densityZeroDimTwoChannel_continuousOn_Ioi :
    ContinuousOn (fun p : ℝ × ℝ ↦ densityZeroDimTwoChannel 1 1 p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hfn : (fun p : ℝ × ℝ ↦ densityZeroDimTwoChannel 1 1 p.1 p.2) = fun p ↦
      (1 / (2 * Real.pi * p.2 ^ 2)) *
        Real.exp (-1 * ((p.1 ^ 2 + p.2 ^ 2 + 1 ^ 2) / (2 * 1 * p.2))) *
        (Real.sinh 1 * (1 ^ 2 * (((p.1 ^ 2 + p.2 ^ 2 + 1 ^ 2) / (2 * 1 * p.2)) ^ 2 - 1) -
          2 * 1 * ((p.1 ^ 2 + p.2 ^ 2 + 1 ^ 2) / (2 * 1 * p.2))) +
          2 * (1 * Real.cosh 1 -
            Real.sinh 1 * (1 - 1 * ((p.1 ^ 2 + p.2 ^ 2 + 1 ^ 2) / (2 * 1 * p.2))))) := by
    ext p
    rw [densityZeroDimTwoChannel_def, cartanVar_def]
  rw [hfn]
  fun_prop (disch := intro p hp; have hv : 0 < p.2 := hp.2; positivity)

/-- Joint non-vacuity witness for `connectedDensity_slit_bridge`,
`connectedDensity_slit_bridge_zeroDimTwoChannel`, and `densityZeroDimTwoChannel_pos` at
$(M, y, \gamma_0) = (2, 1, 1)$ with the smooth compactly supported bump function $\psi = \chi = b$
centered at $1$ with inner radius $1/4$ and outer radius $1/2$: all bridge hypotheses hold
jointly, the slit-jump Fourier-inverted integral equals the paired `densityZeroDimTwoChannel 1 1`
integral, and the paired integral is strictly positive. -/
theorem connectedDensity_slit_bridge_witness :
    let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let phiJumpPair : ℝ → ℂ := fun t ↦
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel 1 t k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel 1 t k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (b v : ℂ))) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (b r : ℂ)
    (0 < (1 : ℝ) ∧
      ContDiff ℝ ((max 4 (2 + 1) : ℕ) : WithTop ℕ∞) (b : ℝ → ℝ) ∧
      HasCompactSupport (b : ℝ → ℝ) ∧
      ContDiff ℝ ((max 2 (2 + 1) : ℕ) : WithTop ℕ∞) (b : ℝ → ℝ) ∧
      tsupport (b : ℝ → ℝ) ⊆ Set.Ioi 0 ∧
      ¬((0 : ℝ) ∈ tsupport (b : ℝ → ℝ) ∧ (1 : ℝ) ∈ tsupport (b : ℝ → ℝ))) ∧
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 2,
        (((opfZeroDim 1 lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose 2 l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) phiJumpPair lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        densityZeroDimTwoChannel 1 1 u v * (b u * b v) : ℝ) : ℂ) ∧
    0 < ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, densityZeroDimTwoChannel 1 1 u v * (b u * b v) := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hts : tsupport (b : ℝ → ℝ) = Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
    norm_num
  have hpos_sub : tsupport (b : ℝ → ℝ) ⊆ Set.Ioi 0 := by
    rw [hts]
    intro v hv
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hv.1
  have h0_not : (0 : ℝ) ∉ tsupport (b : ℝ → ℝ) := by
    rw [hts]
    intro h
    linarith [h.1]
  have havoid : ¬((0 : ℝ) ∈ tsupport (b : ℝ → ℝ) ∧ (1 : ℝ) ∈ tsupport (b : ℝ → ℝ)) :=
    fun h ↦ h0_not h.1
  have hcd4 : ContDiff ℝ ((max 4 (2 + 1) : ℕ) : WithTop ℕ∞) (b : ℝ → ℝ) := b.contDiff
  have hcd2 : ContDiff ℝ ((max 2 (2 + 1) : ℕ) : WithTop ℕ∞) (b : ℝ → ℝ) := b.contDiff
  have hsupp : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have heq := connectedDensity_slit_bridge_zeroDimTwoChannel 1 zero_lt_one
    hcd4 hsupp hcd2 hsupp hpos_sub havoid
  have hfn_pair : slitJumpFourierPair 1 (b : ℝ → ℝ) (b : ℝ → ℝ) = fun t ↦
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel 1 t k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel 1 t k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (b v : ℂ))) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (b r : ℂ) :=
    funext fun t ↦ slitJumpFourierPair_def 1 (b : ℝ → ℝ) (b : ℝ → ℝ) t
  rw [hfn_pair] at heq
  let H : ℝ → ℝ := fun v ↦ ∫ u : ℝ, densityZeroDimTwoChannel 1 1 u v * (b u * b v)
  have hH_zero_out : ∀ v : ℝ, v ∉ Set.Icc (1 / 2 : ℝ) (3 / 2) → H v = 0 := fun v hv ↦ by
    have hbv : b v = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hts])
    simp [H, hbv]
  have hH_nonneg : ∀ v : ℝ, 0 ≤ H v := fun v ↦ by
    by_cases hv : 0 < v
    · refine MeasureTheory.integral_nonneg fun u ↦ ?_
      have hd := (densityZeroDimTwoChannel_pos (u := u) zero_lt_one zero_lt_one hv).le
      exact mul_nonneg hd (mul_nonneg b.nonneg b.nonneg)
    · have hnot : v ∉ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun h ↦
        hv (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h.1)
      rw [hH_zero_out v hnot]
  have hH_1_pos : 0 < H 1 := by
    let g1 : ℝ → ℝ := fun u ↦ densityZeroDimTwoChannel 1 1 u 1 * (b u * b 1)
    have hg1_cont : Continuous g1 := by
      have hrho : Continuous (fun u : ℝ ↦ densityZeroDimTwoChannel 1 1 u 1) :=
        densityZeroDimTwoChannel_continuousOn_Ioi.comp_continuous
          (continuous_id.prodMk continuous_const) fun u ↦ ⟨Set.mem_univ u, zero_lt_one⟩
      exact hrho.mul ((b.continuous).mul continuous_const)
    have hg1_supp : HasCompactSupport g1 :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun u hu ↦ by
        by_contra hnot
        have hbu : b u = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hts])
        exact hu (by simp [g1, hbu])
    have hg1_nonneg : 0 ≤ g1 := fun u ↦
      mul_nonneg (densityZeroDimTwoChannel_pos (u := u) zero_lt_one zero_lt_one zero_lt_one).le
        (mul_nonneg b.nonneg b.nonneg)
    have hb1 : b 1 = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))
    have hg1_1_ne : g1 1 ≠ 0 := by
      have hd := (densityZeroDimTwoChannel_pos (u := 1) zero_lt_one zero_lt_one zero_lt_one).ne'
      simp only [g1, hb1, mul_one, ne_eq]
      exact hd
    exact hg1_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg1_supp hg1_nonneg hg1_1_ne
  have hH_cont_mid : ContinuousOn H (Set.Ioo (1 / 4 : ℝ) 2) := by
    let F : ℝ → ℝ → ℝ := fun v u ↦ densityZeroDimTwoChannel 1 1 u v * (b u * b v)
    have hF_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.2 q.1)
        (Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (1 / 4 : ℝ) 2) := by
      have hsub : Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (1 / 4 : ℝ) 2 ⊆
          Set.univ ×ˢ Set.Ioi (0 : ℝ) := fun q hq ↦
        ⟨Set.mem_univ _, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hq.2.1⟩
      have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ densityZeroDimTwoChannel 1 1 q.1 q.2)
          (Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (1 / 4 : ℝ) 2) :=
        densityZeroDimTwoChannel_continuousOn_Ioi.mono hsub
      have hc2 : ContinuousOn (fun q : ℝ × ℝ ↦ b q.1 * b q.2)
          (Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (1 / 4 : ℝ) 2) :=
        ((b.continuous.comp continuous_fst).mul (b.continuous.comp continuous_snd)).continuousOn
      exact hc1.mul hc2
    obtain ⟨C0, hC0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
    set C : ℝ := max C0 0
    let bound : ℝ → ℝ := (Set.Icc (1 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ C)
    have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume :=
      (MeasureTheory.integrableOn_const (s := Set.Icc (1 / 2 : ℝ) (3 / 2)) (C := C)
        (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have h_meas : ∀ v ∈ Set.Ioo (1 / 4 : ℝ) 2,
        MeasureTheory.AEStronglyMeasurable (F v) MeasureTheory.volume := fun v hv ↦ by
      have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hv.1.le
      have hrho : Continuous (fun u : ℝ ↦ densityZeroDimTwoChannel 1 1 u v) :=
        densityZeroDimTwoChannel_continuousOn_Ioi.comp_continuous
          (continuous_id.prodMk continuous_const) fun u ↦ ⟨Set.mem_univ u, hv_pos⟩
      exact (hrho.mul ((b.continuous).mul continuous_const)).aestronglyMeasurable
    have h_bound : ∀ v ∈ Set.Ioo (1 / 4 : ℝ) 2, ∀ᵐ u ∂MeasureTheory.volume,
        ‖F v u‖ ≤ bound u := fun v hv ↦ .of_forall fun u ↦ by
      dsimp only [bound]
      by_cases hu : u ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)
      · rw [Set.indicator_of_mem hu]
        exact (hC0 (u, v) ⟨hu, ⟨hv.1.le, hv.2.le⟩⟩).trans (le_max_left _ _)
      · have hbu : b u = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hts])
        rw [Set.indicator_of_notMem hu]
        simp [F, hbu]
    have h_cont : ∀ᵐ u ∂MeasureTheory.volume,
        ContinuousOn (fun v ↦ F v u) (Set.Ioo (1 / 4 : ℝ) 2) := .of_forall fun u ↦ by
      have hc1 : ContinuousOn (fun v : ℝ ↦ densityZeroDimTwoChannel 1 1 u v)
          (Set.Ioo (1 / 4 : ℝ) 2) :=
        densityZeroDimTwoChannel_continuousOn_Ioi.comp
          (continuous_const.prodMk continuous_id).continuousOn fun v hv ↦
          ⟨Set.mem_univ _, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hv.1.le⟩
      exact hc1.mul (continuousOn_const.mul b.continuous.continuousOn)
    exact MeasureTheory.continuousOn_of_dominated h_meas h_bound hbound_int h_cont
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun v ↦ by
    rcases lt_or_ge v (1 / 2 : ℝ) with hv1 | hv1
    · have hev : H =ᶠ[nhds v] 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hv1) fun t ht ↦
          hH_zero_out t fun hmem ↦ by linarith [hmem.1, Set.mem_Iio.mp ht]
      exact (continuousAt_const.congr hev.symm)
    · rcases lt_or_ge v (2 : ℝ) with hv2 | hv2
      · exact hH_cont_mid.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hv2⟩)
      · have hev : H =ᶠ[nhds v] 0 :=
          Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (3 / 2 : ℝ) < v)) fun t ht ↦
            hH_zero_out t fun hmem ↦ by linarith [hmem.2, Set.mem_Ioi.mp ht]
        exact (continuousAt_const.congr hev.symm)
  have hH_supp : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv ↦ by
      by_contra hnot
      exact hv (hH_zero_out v hnot)
  have hH_pos : 0 < ∫ v : ℝ, H v :=
    hH_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hH_supp hH_nonneg hH_1_pos.ne'
  have hH_Ioi_eq : (∫ v in Set.Ioi (0 : ℝ), H v) = ∫ v : ℝ, H v := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1
    ext v
    by_cases hv : v ∈ Set.Ioi (0 : ℝ)
    · simp [hv]
    · have hnot : v ∉ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun hmem ↦
        hv (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hmem.1)
      simp [hv, hH_zero_out v hnot]
  refine ⟨⟨zero_lt_one, hcd4, hsupp, hcd2, hpos_sub, havoid⟩, heq, ?_⟩
  rw [show (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
    densityZeroDimTwoChannel 1 1 u v * (b u * b v)) = ∫ v in Set.Ioi (0 : ℝ), H v from rfl,
    hH_Ioi_eq]
  exact hH_pos

end

end Papers.arxiv_2308_05682
