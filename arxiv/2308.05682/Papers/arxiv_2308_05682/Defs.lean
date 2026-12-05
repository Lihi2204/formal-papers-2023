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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Core Definitions for Complex Eigenvalue Densities of the Wigner Reaction Matrix

Definitions of the tight-binding Hamiltonian, Wigner reaction matrix, Heidelberg scattering matrix,
two-resolvent trace correlator and its spectral and Fourier decompositions, Cartan parametrization,
differential operators, nonlinear $\sigma$-model kernels (disconnected and connected), and explicit
zero-dimensional and quasi-1D eigenvalue densities.

## Main declarations

- `tightBindingHamiltonian`: nearest-neighbor tight-binding Anderson / quantum-graph Hamiltonian.
- `IsOrthogonalCoupling`: orthogonality $W^{\dagger} W = \mathrm{diag}(\gamma_c)$ of channel
  coupling vectors.
- `wignerReactionMatrix`: the Wigner reaction matrix $\mathbf{K}(z) = W^{\dagger}(z I - H)^{-1} W$.
- `heidelbergScatteringMatrix`: the Heidelberg scattering matrix
  $S = (I - i\mathbf{K})(I + i\mathbf{K})^{-1}$.
- `resolventTraceProduct`, `spectralDiagSum`, `spectralOffDiagSum`, `fourierSpectralDiag`,
  `fourierSpectralOffDiag`: the two-resolvent trace correlator and its spectral and Fourier
  decompositions.
- `cartanVar`, `planarLaplacian`, `quarterLaplacian`, `legendreDiffOp`: Cartan coordinate
  $x_\gamma(u, v) = (u^2 + v^2 + \gamma^2)/(2\gamma v)$ and differential operators.
- `sigmaDisconnectedKernel`, `sigmaDisconnectedDiagKernel`, `sigmaKernelProd`,
  `sigmaConnectedKernel`, `connectedDensityPreSum`, `connectedDensity`, `twoChannelDensity`:
  disconnected and connected $\sigma$-model kernels and eigenvalue density formulas.
- `opfZeroDim`, `densityZeroDimOneChannel`, `densityZeroDimTwoChannel`, `quasiOneDimParam`,
  `opfQuasiOneDim`, `quasiOneDimCartanDensity`, `densityQuasiOneDimOneChannel`: zero-dimensional
  and quasi-1D order parameter functions and exact eigenvalue densities.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Eqs. `\ref{tightbinding}`, `\ref{1}`, `\ref{orth}`, `\ref{corr1}`, `\ref{corr2diag}`,
  `\ref{corr2off}`, `\ref{corr3diag}`, `\ref{corr3off}`, `\ref{corrSUSYdisc}`, `\ref{corrG}`,
  `\ref{denKcontB}`, `\ref{denKcontFINA}`, `\ref{xdef}`, `\ref{twochannonequiv}`,
  `\ref{xdefnoneq}`, `\ref{zeromode}`, `\ref{pq_def}`, `\ref{singlechan0d}`,
  `\ref{2chan0dequiv}`, `\ref{singlechan1d}`, and `\ref{Legendre_dif}`.

## Formalization notes

- Corrected typographical omissions in `arXiv:2308.05682v1`: channel index $\gamma_b$ in the
  $b$-sum of Eq. `\ref{corrSUSYdisc}` (alongside diagonal vs. double-sum multiplicity for $M > 1$);
  missing factor $q$ in the linear-in-$\lambda, \lambda_1$ denominator/numerator terms of Eqs.
  `\ref{corrG}`, `\ref{corrGperf1}`, `\ref{corrGperf2}`; denominator indices $x_1 - \lambda$ and
  $x_2 - \lambda$ in Eq. `\ref{twochannonequiv}`; missing factor $y$ in the exponential
  $\exp(-y x_\gamma)$ of Eqs. `\ref{singlechan0d}` and `\ref{2chan0dequiv}`, and missing
  factors of $y$ in $y^2(x_\gamma^2 - 1) - 2 y x_\gamma$ and $\sinh y\,(1 - y x_\gamma)$ in
  Eq. `\ref{2chan0dequiv}`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Matrix

/-- Tight-binding Anderson / quantum-graph Hamiltonian
$H = \sum_{r} V(r)\lvert r\rangle\langle r\rvert +
\sum_{r \sim r'} (t_{r r'} \lvert r\rangle\langle r'\rvert +
t_{r' r} \lvert r'\rangle\langle r\rvert)$
on a finite graph `G` with on-site potentials `V` and nearest-neighbor hoppings `t`. -/
noncomputable def tightBindingHamiltonian {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (V : Fin N → ℝ) (t : Fin N → Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (∑ i : Fin N, (V i : ℂ) • Matrix.single i i 1) +
    ∑ e ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ G.Adj p.1 p.2 ∧ p.1 < p.2),
      (t e.1 e.2 • Matrix.single e.1 e.2 1 + t e.2 e.1 • Matrix.single e.2 e.1 1)

/-- Unfolding lemma for `tightBindingHamiltonian`. -/
theorem tightBindingHamiltonian_def {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (V : Fin N → ℝ) (t : Fin N → Fin N → ℂ) :
    tightBindingHamiltonian G V t =
      (∑ i : Fin N, (V i : ℂ) • Matrix.single i i 1) +
        ∑ e ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ G.Adj p.1 p.2 ∧ p.1 < p.2),
          (t e.1 e.2 • Matrix.single e.1 e.2 1 + t e.2 e.1 • Matrix.single e.2 e.1 1) := by
  unfold tightBindingHamiltonian
  rfl

/-- Entrywise evaluation of `tightBindingHamiltonian`. -/
@[simp]
theorem tightBindingHamiltonian_apply {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (V : Fin N → ℝ) (t : Fin N → Fin N → ℂ) (i j : Fin N) :
    tightBindingHamiltonian G V t i j =
      if i = j then (V i : ℂ) else if G.Adj i j then t i j else 0 := by
  rw [tightBindingHamiltonian_def, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  have hdiag :
      (∑ k : Fin N, ((V k : ℂ) • Matrix.single k k (1 : ℂ)) i j) =
        if i = j then (V i : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ¬(k = i ∧ k = j) := fun h ↦ hij (h.1.symm.trans h.2)
      simp [hne]
  have hedge :
      (∑ e ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ G.Adj p.1 p.2 ∧ p.1 < p.2),
          (t e.1 e.2 • Matrix.single e.1 e.2 (1 : ℂ) +
            t e.2 e.1 • Matrix.single e.2 e.1 (1 : ℂ)) i j) =
        if i = j then 0 else if G.Adj i j then t i j else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hne : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2.2.ne
      have h1 : ¬(e.1 = i ∧ e.2 = i) := fun h ↦ hne (h.1.trans h.2.symm)
      have h2 : ¬(e.2 = i ∧ e.1 = i) := fun h ↦ hne (h.2.trans h.1.symm)
      simp [h1, h2]
    · rw [ite_eq_right hij]
      by_cases hadj : G.Adj i j
      · rw [ite_eq_left hadj]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [Finset.sum_eq_single (i, j)]
          · simp [hij, Ne.symm hij]
          · intro e he hene
            have he_lt : e.1 < e.2 := (Finset.mem_filter.mp he).2.2
            have h1 : ¬(e.1 = i ∧ e.2 = j) := fun h ↦ hene (Prod.ext h.1 h.2)
            have h2 : ¬(e.2 = i ∧ e.1 = j) := fun h ↦ by
              have : j < i := by rw [← h.1, ← h.2]; exact he_lt
              exact absurd (hlt.trans this) (lt_irrefl i)
            simp [h1, h2]
          · intro hmem
            exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩))
        · rw [Finset.sum_eq_single (j, i)]
          · simp [hij, Ne.symm hij]
          · intro e he hene
            have he_lt : e.1 < e.2 := (Finset.mem_filter.mp he).2.2
            have h1 : ¬(e.1 = i ∧ e.2 = j) := fun h ↦ by
              have : i < j := by rw [← h.1, ← h.2]; exact he_lt
              exact absurd (hgt.trans this) (lt_irrefl j)
            have h2 : ¬(e.2 = i ∧ e.1 = j) := fun h ↦ hene (Prod.ext h.2 h.1)
            simp [h1, h2]
          · intro hmem
            exact False.elim
              (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hgt⟩))
      · rw [ite_eq_right hadj]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have he_adj : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.1
        have h1 : ¬(e.1 = i ∧ e.2 = j) := fun h ↦ hadj (h.1 ▸ h.2 ▸ he_adj)
        have h2 : ¬(e.2 = i ∧ e.1 = j) := fun h ↦ hadj (h.1 ▸ h.2 ▸ he_adj.symm)
        simp [h1, h2]
  rw [hdiag, hedge]
  by_cases hij : i = j <;> simp [hij]

/-- Channel coupling orthogonality $W^{\dagger} W = \mathrm{diag}(\gamma_1, \ldots, \gamma_M)$
for an $N \times M$ coupling matrix $W$. -/
def IsOrthogonalCoupling {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℂ) (γ : Fin M → ℝ) : Prop :=
  Wᴴ * W = Matrix.diagonal (fun c ↦ (γ c : ℂ))

/-- Unfolding lemma for `IsOrthogonalCoupling`. -/
theorem isOrthogonalCoupling_def {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℂ) (γ : Fin M → ℝ) :
    IsOrthogonalCoupling W γ ↔ Wᴴ * W = Matrix.diagonal (fun c ↦ (γ c : ℂ)) := by
  unfold IsOrthogonalCoupling
  rfl

/-- The Wigner reaction matrix $\mathbf{K}(z) = W^{\dagger} (z I_N - H)^{-1} W$. -/
noncomputable def wignerReactionMatrix {N M : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (W : Matrix (Fin N) (Fin M) ℂ) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Wᴴ * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - H)⁻¹ * W

/-- Unfolding lemma for `wignerReactionMatrix`. -/
theorem wignerReactionMatrix_def {N M : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (W : Matrix (Fin N) (Fin M) ℂ) (z : ℂ) :
    wignerReactionMatrix H W z = Wᴴ * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - H)⁻¹ * W := by
  unfold wignerReactionMatrix
  rfl

/-- The Heidelberg scattering matrix $S = (I_M - i \mathbf{K})(I_M + i \mathbf{K})^{-1}$. -/
noncomputable def heidelbergScatteringMatrix {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ((1 : Matrix (Fin M) (Fin M) ℂ) - Complex.I • K) *
    ((1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K)⁻¹

/-- Unfolding lemma for `heidelbergScatteringMatrix`. -/
theorem heidelbergScatteringMatrix_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℂ) :
    heidelbergScatteringMatrix K =
      ((1 : Matrix (Fin M) (Fin M) ℂ) - Complex.I • K) *
        ((1 : Matrix (Fin M) (Fin M) ℂ) + Complex.I • K)⁻¹ := by
  unfold heidelbergScatteringMatrix
  rfl

/-- Product of resolvent traces $\mathrm{Tr}(z - \mathbf{K}_+)^{-1}
\mathrm{Tr}(\bar{z} - \mathbf{K}_-)^{-1}$ for $z = p + i q$ and $\bar{z} = p - i q$. -/
noncomputable def resolventTraceProduct {M : ℕ} (KPlus KMinus : Matrix (Fin M) (Fin M) ℂ)
    (p q : ℝ) : ℂ :=
  Matrix.trace (((p : ℂ) + (q : ℂ) * Complex.I) • (1 : Matrix (Fin M) (Fin M) ℂ) - KPlus)⁻¹ *
    Matrix.trace (((p : ℂ) - (q : ℂ) * Complex.I) • (1 : Matrix (Fin M) (Fin M) ℂ) - KMinus)⁻¹

/-- Unfolding lemma for `resolventTraceProduct`. -/
theorem resolventTraceProduct_def {M : ℕ} (KPlus KMinus : Matrix (Fin M) (Fin M) ℂ) (p q : ℝ) :
    resolventTraceProduct KPlus KMinus p q =
      Matrix.trace
          (((p : ℂ) + (q : ℂ) * Complex.I) • (1 : Matrix (Fin M) (Fin M) ℂ) - KPlus)⁻¹ *
        Matrix.trace
          (((p : ℂ) - (q : ℂ) * Complex.I) • (1 : Matrix (Fin M) (Fin M) ℂ) - KMinus)⁻¹ := by
  unfold resolventTraceProduct
  rfl

/-- Diagonal spectral contribution $\sum_{c=1}^M \frac{1}{(p - u_c)^2 + (q + v_c)^2}$
for eigenvalues $K_c = u_c - i v_c$. -/
noncomputable def spectralDiagSum {M : ℕ} (u v : Fin M → ℝ) (p q : ℝ) : ℝ :=
  ∑ c : Fin M, 1 / ((p - u c) ^ 2 + (q + v c) ^ 2)

/-- Unfolding lemma for `spectralDiagSum`. -/
theorem spectralDiagSum_def {M : ℕ} (u v : Fin M → ℝ) (p q : ℝ) :
    spectralDiagSum u v p q = ∑ c : Fin M, 1 / ((p - u c) ^ 2 + (q + v c) ^ 2) := by
  unfold spectralDiagSum
  rfl

/-- Off-diagonal spectral contribution
$\sum_{c \ne c'} \frac{1}{(z - K_c)(\bar{z} - \overline{K_{c'}})}$ for $K_c = u_c - i v_c$. -/
noncomputable def spectralOffDiagSum {M : ℕ} (u v : Fin M → ℝ) (p q : ℝ) : ℂ :=
  ∑ c : Fin M, ∑ c' ∈ Finset.univ.erase c,
    1 / ((((p : ℂ) + (q : ℂ) * Complex.I) - ((u c : ℂ) - (v c : ℂ) * Complex.I)) *
         (((p : ℂ) - (q : ℂ) * Complex.I) - ((u c' : ℂ) + (v c' : ℂ) * Complex.I)))

/-- Unfolding lemma for `spectralOffDiagSum`. -/
theorem spectralOffDiagSum_def {M : ℕ} (u v : Fin M → ℝ) (p q : ℝ) :
    spectralOffDiagSum u v p q =
      ∑ c : Fin M, ∑ c' ∈ Finset.univ.erase c,
        1 / ((((p : ℂ) + (q : ℂ) * Complex.I) - ((u c : ℂ) - (v c : ℂ) * Complex.I)) *
             (((p : ℂ) - (q : ℂ) * Complex.I) - ((u c' : ℂ) + (v c' : ℂ) * Complex.I))) := by
  unfold spectralOffDiagSum
  rfl

/-- Fourier transform of the diagonal spectral contribution, analytically continued in $q$. -/
noncomputable def fourierSpectralDiag {M : ℕ} (u v : Fin M → ℝ) (k : ℝ) (q : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ c : Fin M,
    Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I - ((|k| : ℝ) : ℂ) * (q + (v c : ℂ))) /
      (q + (v c : ℂ))

/-- Unfolding lemma for `fourierSpectralDiag`. -/
theorem fourierSpectralDiag_def {M : ℕ} (u v : Fin M → ℝ) (k : ℝ) (q : ℂ) :
    fourierSpectralDiag u v k q =
      (1 / 2 : ℂ) * ∑ c : Fin M,
        Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I - ((|k| : ℝ) : ℂ) * (q + (v c : ℂ))) /
          (q + (v c : ℂ)) := by
  unfold fourierSpectralDiag
  rfl

/-- Fourier transform of the off-diagonal spectral contribution, analytically continued in $q$. -/
noncomputable def fourierSpectralOffDiag {M : ℕ} (u v : Fin M → ℝ) (k : ℝ) (q : ℂ) : ℂ :=
  ∑ c : Fin M, ∑ c' ∈ Finset.univ.erase c,
    (-Complex.I / (((u c - u c' : ℝ) : ℂ) - Complex.I * (2 * q + ((v c + v c' : ℝ) : ℂ)))) *
      ((if k < 0 then
          Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I + (k : ℂ) * (q + (v c : ℂ)))
        else 0) +
       (if 0 < k then
          Complex.exp (((k * u c' : ℝ) : ℂ) * Complex.I - (k : ℂ) * (q + (v c' : ℂ)))
        else 0))

/-- Unfolding lemma for `fourierSpectralOffDiag`. -/
theorem fourierSpectralOffDiag_def {M : ℕ} (u v : Fin M → ℝ) (k : ℝ) (q : ℂ) :
    fourierSpectralOffDiag u v k q =
      ∑ c : Fin M, ∑ c' ∈ Finset.univ.erase c,
        (-Complex.I / (((u c - u c' : ℝ) : ℂ) - Complex.I * (2 * q + ((v c + v c' : ℝ) : ℂ)))) *
          ((if k < 0 then
              Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I + (k : ℂ) * (q + (v c : ℂ)))
            else 0) +
           (if 0 < k then
              Complex.exp (((k * u c' : ℝ) : ℂ) * Complex.I - (k : ℂ) * (q + (v c' : ℂ)))
            else 0)) := by
  unfold fourierSpectralOffDiag
  rfl

/-- The Cartan radial variable $x_\gamma(u, v) = \frac{u^2 + v^2 + \gamma^2}{2 \gamma v}$. -/
noncomputable def cartanVar (γ u v : ℝ) : ℝ :=
  (u ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v)

/-- Unfolding lemma for `cartanVar`. -/
theorem cartanVar_def (γ u v : ℝ) :
    cartanVar γ u v = (u ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) := by
  unfold cartanVar
  rfl

/-- The reflection coefficient modulus $r = (x - 1) / (x + 1)$ in single-channel scattering. -/
noncomputable def reflectionModulus (x : ℝ) : ℝ :=
  (x - 1) / (x + 1)

/-- Unfolding lemma for `reflectionModulus`. -/
theorem reflectionModulus_def (x : ℝ) :
    reflectionModulus x = (x - 1) / (x + 1) := by
  unfold reflectionModulus
  rfl

/-- Two-dimensional Euclidean Laplacian $\partial_p^2 f + \partial_q^2 f$. -/
noncomputable def planarLaplacian (f : ℝ → ℝ → ℝ) (p q : ℝ) : ℝ :=
  deriv (fun p' ↦ deriv (fun p'' ↦ f p'' q) p') p +
    deriv (fun q' ↦ deriv (fun q'' ↦ f p q'') q') q

/-- Unfolding lemma for `planarLaplacian`. -/
theorem planarLaplacian_def (f : ℝ → ℝ → ℝ) (p q : ℝ) :
    planarLaplacian f p q =
      deriv (fun p' ↦ deriv (fun p'' ↦ f p'' q) p') p +
        deriv (fun q' ↦ deriv (fun q'' ↦ f p q'') q') q := by
  unfold planarLaplacian
  rfl

/-- Quarter Laplacian $\mathcal{L}_{p,q} = \frac{1}{4}(\partial_p^2 + \partial_q^2)$. -/
noncomputable def quarterLaplacian (f : ℝ → ℝ → ℝ) (p q : ℝ) : ℝ :=
  (1 / 4 : ℝ) * planarLaplacian f p q

/-- Unfolding lemma for `quarterLaplacian`. -/
theorem quarterLaplacian_def (f : ℝ → ℝ → ℝ) (p q : ℝ) :
    quarterLaplacian f p q = (1 / 4 : ℝ) * planarLaplacian f p q := by
  unfold quarterLaplacian
  rfl

/-- The Legendre-type differential operator
$\mathcal{L}_x \Phi(x) = \frac{d}{dx}\left((x^2 - 1)\frac{d\Phi}{dx}\right)$. -/
noncomputable def legendreDiffOp (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun t ↦ (t ^ 2 - 1) * deriv Φ t) x

/-- Unfolding lemma for `legendreDiffOp`. -/
theorem legendreDiffOp_def (Φ : ℝ → ℝ) (x : ℝ) :
    legendreDiffOp Φ x = deriv (fun t ↦ (t ^ 2 - 1) * deriv Φ t) x := by
  unfold legendreDiffOp
  rfl

/-- Disconnected $\sigma$-model correlator $C_\alpha^{(disc)}(p, q)$ of Eq. `\ref{corrSUSYdisc}`
with the channel index in the $b$-sum corrected to $\gamma_b$. -/
noncomputable def sigmaDisconnectedKernel {M : ℕ} (γ : Fin M → ℝ) (E ν p q : ℝ) : ℂ :=
  (∑ c : Fin M,
      1 / (((p - γ c * E / 2 : ℝ) : ℂ) - Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) *
    ∑ b : Fin M,
      1 / (((p - γ b * E / 2 : ℝ) : ℂ) + Complex.I * ((q + Real.pi * ν * γ b : ℝ) : ℂ))

/-- Unfolding lemma for `sigmaDisconnectedKernel`. -/
theorem sigmaDisconnectedKernel_def {M : ℕ} (γ : Fin M → ℝ) (E ν p q : ℝ) :
    sigmaDisconnectedKernel γ E ν p q =
      (∑ c : Fin M,
          1 / (((p - γ c * E / 2 : ℝ) : ℂ) - Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) *
        ∑ b : Fin M,
          1 / (((p - γ b * E / 2 : ℝ) : ℂ) + Complex.I * ((q + Real.pi * ν * γ b : ℝ) : ℂ)) := by
  unfold sigmaDisconnectedKernel
  rfl

/-- Diagonal ($c = b$) part of the disconnected $\sigma$-model correlator, yielding
$\sum_{c=1}^M \delta(u)\delta(v - \gamma_c)$ at $E = 0$, $\pi\nu(0) = 1$. -/
noncomputable def sigmaDisconnectedDiagKernel {M : ℕ} (γ : Fin M → ℝ) (E ν p q : ℝ) : ℂ :=
  ∑ c : Fin M,
    (1 / (((p - γ c * E / 2 : ℝ) : ℂ) - Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) *
      (1 / (((p - γ c * E / 2 : ℝ) : ℂ) + Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ)))

/-- Unfolding lemma for `sigmaDisconnectedDiagKernel`. -/
theorem sigmaDisconnectedDiagKernel_def {M : ℕ} (γ : Fin M → ℝ) (E ν p q : ℝ) :
    sigmaDisconnectedDiagKernel γ E ν p q =
      ∑ c : Fin M,
        (1 / (((p - γ c * E / 2 : ℝ) : ℂ) - Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) *
          (1 /
            (((p - γ c * E / 2 : ℝ) : ℂ) + Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) := by
  unfold sigmaDisconnectedDiagKernel
  rfl

/-- Channel product appearing in the connected $\sigma$-model kernel $\mathcal{R}_M$. -/
noncomputable def sigmaKernelProd {M : ℕ} (γ : Fin M → ℝ) (E ν lam lam1 p q : ℝ) : ℝ :=
  ∏ c : Fin M,
    ((p - γ c * E / 2) ^ 2 + q ^ 2 + 2 * Real.pi * ν * γ c * q * lam + (Real.pi * ν * γ c) ^ 2) /
    ((p - γ c * E / 2) ^ 2 + q ^ 2 + 2 * Real.pi * ν * γ c * q * lam1 + (Real.pi * ν * γ c) ^ 2)

/-- Unfolding lemma for `sigmaKernelProd`. -/
theorem sigmaKernelProd_def {M : ℕ} (γ : Fin M → ℝ) (E ν lam lam1 p q : ℝ) :
    sigmaKernelProd γ E ν lam lam1 p q =
      ∏ c : Fin M,
        ((p - γ c * E / 2) ^ 2 + q ^ 2 + 2 * Real.pi * ν * γ c * q * lam +
          (Real.pi * ν * γ c) ^ 2) /
        ((p - γ c * E / 2) ^ 2 + q ^ 2 + 2 * Real.pi * ν * γ c * q * lam1 +
          (Real.pi * ν * γ c) ^ 2) := by
  unfold sigmaKernelProd
  rfl

/-- Connected $\sigma$-model kernel $\mathcal{R}_M(p, q \mid \lambda, \lambda_1)$. -/
noncomputable def sigmaConnectedKernel {M : ℕ} (γ : Fin M → ℝ) (E ν lam lam1 p q : ℝ) : ℝ :=
  quarterLaplacian (fun p' q' ↦ sigmaKernelProd γ E ν lam lam1 p' q') p q

/-- Unfolding lemma for `sigmaConnectedKernel`. -/
theorem sigmaConnectedKernel_def {M : ℕ} (γ : Fin M → ℝ) (E ν lam lam1 p q : ℝ) :
    sigmaConnectedKernel γ E ν lam lam1 p q =
      quarterLaplacian (fun p' q' ↦ sigmaKernelProd γ E ν lam lam1 p' q') p q := by
  unfold sigmaConnectedKernel
  rfl

/-- Connected eigenvalue density in pre-collapsed binomial sum form over $l = 1, \ldots, M$. -/
noncomputable def connectedDensityPreSum (M : ℕ) (F : ℝ → ℝ → ℝ) (γ u v : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * planarLaplacian (fun u' v' ↦
    let x' := cartanVar γ u' v'
    ∫ lam in (-1 : ℝ)..1, ∑ l ∈ Finset.Icc 1 M,
      (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
        iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * (F lam t / (t - lam) ^ 2)) x') u v

/-- Unfolding lemma for `connectedDensityPreSum`. -/
theorem connectedDensityPreSum_def (M : ℕ) (F : ℝ → ℝ → ℝ) (γ u v : ℝ) :
    connectedDensityPreSum M F γ u v =
      (1 / (4 * Real.pi)) * planarLaplacian (fun u' v' ↦
        let x' := cartanVar γ u' v'
        ∫ lam in (-1 : ℝ)..1, ∑ l ∈ Finset.Icc 1 M,
          (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
            iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * (F lam t / (t - lam) ^ 2)) x') u v := by
  unfold connectedDensityPreSum
  rfl

/-- Collapsed connected eigenvalue density $\rho_M^{(con)}(u, v)$ for $M$ equivalent channels. -/
noncomputable def connectedDensity (M : ℕ) (F : ℝ → ℝ → ℝ) (γ u v : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
    planarLaplacian (fun u' v' ↦
      let x' := cartanVar γ u' v'
      ∫ lam in (-1 : ℝ)..1,
        (x' - lam) ^ M * iteratedDeriv (M - 1) (fun t ↦ F lam t / (t - lam) ^ 2) x') u v

/-- Unfolding lemma for `connectedDensity`. -/
theorem connectedDensity_def (M : ℕ) (F : ℝ → ℝ → ℝ) (γ u v : ℝ) :
    connectedDensity M F γ u v =
      (1 / (4 * Real.pi)) * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
        planarLaplacian (fun u' v' ↦
          let x' := cartanVar γ u' v'
          ∫ lam in (-1 : ℝ)..1,
            (x' - lam) ^ M * iteratedDeriv (M - 1) (fun t ↦ F lam t / (t - lam) ^ 2) x') u v := by
  unfold connectedDensity
  rfl

/-- Connected eigenvalue density $\rho_{\gamma_1, \gamma_2}(u, v)$ for two non-equivalent
channels with couplings $\gamma_1 \ne \gamma_2$. -/
noncomputable def twoChannelDensity (F : ℝ → ℝ → ℝ) (γ₁ γ₂ u v : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * planarLaplacian (fun u' v' ↦
    let x₁ := cartanVar γ₁ u' v';
    let x₂ := cartanVar γ₂ u' v';
    -(∫ lam in (-1 : ℝ)..1, (F lam x₁ - F lam x₂) / (x₁ - x₂)) +
      ∫ lam in (-1 : ℝ)..1, (F lam x₁ / (x₁ - lam) + F lam x₂ / (x₂ - lam))) u v

/-- Unfolding lemma for `twoChannelDensity`. -/
theorem twoChannelDensity_def (F : ℝ → ℝ → ℝ) (γ₁ γ₂ u v : ℝ) :
    twoChannelDensity F γ₁ γ₂ u v =
      (1 / (4 * Real.pi)) * planarLaplacian (fun u' v' ↦
        let x₁ := cartanVar γ₁ u' v';
        let x₂ := cartanVar γ₂ u' v';
        -(∫ lam in (-1 : ℝ)..1, (F lam x₁ - F lam x₂) / (x₁ - x₂)) +
          ∫ lam in (-1 : ℝ)..1,
            (F lam x₁ / (x₁ - lam) + F lam x₂ / (x₂ - lam))) u v := by
  unfold twoChannelDensity
  rfl

/-- Zero-dimensional order parameter function
$\mathcal{F}^{(0d)}(\lambda, x) = e^{-y(x - \lambda)}$. -/
noncomputable def opfZeroDim (y lam x : ℝ) : ℝ :=
  Real.exp (-y * (x - lam))

/-- Unfolding lemma for `opfZeroDim`. -/
theorem opfZeroDim_def (y lam x : ℝ) :
    opfZeroDim y lam x = Real.exp (-y * (x - lam)) := by
  unfold opfZeroDim
  rfl

/-- Explicit zero-dimensional eigenvalue density $\rho_{0d, M=1}(u, v)$ for a single channel. -/
noncomputable def densityZeroDimOneChannel (y γ u v : ℝ) : ℝ :=
  let x := cartanVar γ u v
  (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-y * x) *
    (y * Real.cosh y - Real.sinh y * (1 - y * x))

/-- Unfolding lemma for `densityZeroDimOneChannel`. -/
theorem densityZeroDimOneChannel_def (y γ u v : ℝ) :
    densityZeroDimOneChannel y γ u v =
      let x := cartanVar γ u v
      (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-y * x) *
        (y * Real.cosh y - Real.sinh y * (1 - y * x)) := by
  unfold densityZeroDimOneChannel
  rfl

/-- Explicit zero-dimensional eigenvalue density $\rho_{0d, M=2}(u, v)$ for two equivalent
channels. -/
noncomputable def densityZeroDimTwoChannel (y γ u v : ℝ) : ℝ :=
  let x := cartanVar γ u v
  (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-y * x) *
    (Real.sinh y * (y ^ 2 * (x ^ 2 - 1) - 2 * y * x) +
     2 * (y * Real.cosh y - Real.sinh y * (1 - y * x)))

/-- Unfolding lemma for `densityZeroDimTwoChannel`. -/
theorem densityZeroDimTwoChannel_def (y γ u v : ℝ) :
    densityZeroDimTwoChannel y γ u v =
      let x := cartanVar γ u v
      (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-y * x) *
        (Real.sinh y * (y ^ 2 * (x ^ 2 - 1) - 2 * y * x) +
         2 * (y * Real.cosh y - Real.sinh y * (1 - y * x))) := by
  unfold densityZeroDimTwoChannel
  rfl

/-- Bessel argument parameter $\kappa \sqrt{(t + 1) / 2}$ in the quasi-1D wire model. -/
noncomputable def quasiOneDimParam (κ t : ℝ) : ℝ :=
  κ * Real.sqrt ((t + 1) / 2)

/-- Unfolding lemma for `quasiOneDimParam`. -/
theorem quasiOneDimParam_def (κ t : ℝ) :
    quasiOneDimParam κ t = κ * Real.sqrt ((t + 1) / 2) := by
  unfold quasiOneDimParam
  rfl

/-- Quasi-1D order parameter function
$\mathcal{F}^{(1d)}(\lambda, x) = K_0(a) b I_1(b) + a K_1(a) I_0(b)$. -/
noncomputable def opfQuasiOneDim (κ lam x : ℝ) : ℝ :=
  let a := quasiOneDimParam κ x
  let b := quasiOneDimParam κ lam
  Real.besselK 0 a * b * Real.besselI 1 b + a * Real.besselK 1 a * Real.besselI 0 b

/-- Unfolding lemma for `opfQuasiOneDim`. -/
theorem opfQuasiOneDim_def (κ lam x : ℝ) :
    opfQuasiOneDim κ lam x =
      let a := quasiOneDimParam κ x
      let b := quasiOneDimParam κ lam
      Real.besselK 0 a * b * Real.besselI 1 b + a * Real.besselK 1 a * Real.besselI 0 b := by
  unfold opfQuasiOneDim
  rfl

/-- Quasi-1D Cartan radial density factor $P_0(x)$ in Eq. `\ref{singlechan1d}`. -/
noncomputable def quasiOneDimCartanDensity (κ x : ℝ) : ℝ :=
  let a := quasiOneDimParam κ x
  (κ ^ 2 / 4) * (Real.besselI 2 κ * Real.besselK 0 a +
    Real.besselI 1 κ * Real.sqrt ((x + 1) / 2) * Real.besselK 1 a)

/-- Unfolding lemma for `quasiOneDimCartanDensity`. -/
theorem quasiOneDimCartanDensity_def (κ x : ℝ) :
    quasiOneDimCartanDensity κ x =
      let a := quasiOneDimParam κ x
      (κ ^ 2 / 4) * (Real.besselI 2 κ * Real.besselK 0 a +
        Real.besselI 1 κ * Real.sqrt ((x + 1) / 2) * Real.besselK 1 a) := by
  unfold quasiOneDimCartanDensity
  rfl

/-- Explicit single-channel quasi-1D eigenvalue density
$\rho_{1d, M=1}(u, v) = \frac{1}{2\pi v^2} P_0(x_\gamma)$. -/
noncomputable def densityQuasiOneDimOneChannel (κ γ u v : ℝ) : ℝ :=
  (1 / (2 * Real.pi * v ^ 2)) * quasiOneDimCartanDensity κ (cartanVar γ u v)

/-- Unfolding lemma for `densityQuasiOneDimOneChannel`. -/
theorem densityQuasiOneDimOneChannel_def (κ γ u v : ℝ) :
    densityQuasiOneDimOneChannel κ γ u v =
      (1 / (2 * Real.pi * v ^ 2)) * quasiOneDimCartanDensity κ (cartanVar γ u v) := by
  unfold densityQuasiOneDimOneChannel
  rfl

end

end Papers.arxiv_2308_05682
