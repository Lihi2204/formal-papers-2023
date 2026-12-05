module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najam Us Saqib, Shumei Hou, Sung Ho Chae,
   Sang-Woon Jeon, "Reconfigurable Intelligent Surface Aided Hybrid Beamforming: Optimal
   Placement and Beamforming Design", arXiv:2303.11763 (v1), https://arxiv.org/abs/2303.11763v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11763.NetworkAndChannel

/-!
# Section IV-A, IV-B, and IV-C (Part 1): Analog Beamforming, RIS Reflection, and Lemma 1

This module formalizes Sections IV-A, IV-B, and the beam-scanning and Lemma 1 portion of
Section IV-C of `arXiv:2303.11763v1` under standard Lean axioms:
- **Section IV-A (Analog Beamforming at the BS, eqs. 19–20)**:
  3D planar sub-array analog steering vector $\mathbf{f}(\theta, \phi)$ (eq. 19), its unit norm
  $\|\mathbf{f}(\theta, \phi)\|^2 = 1$ and coherent array gain $\sqrt{M}$, and the finite BS
  analog beamforming codebook $\mathcal{F}^{[\mathrm{BS}]}$ of cardinality at most $V_1 V_2$
  (eq. 20).
- **Section IV-B (RIS Reflection Procedure, eqs. 21–24)**:
  Phase reflection coefficient $\sigma_{j,n}(\theta_j^{(r,0)}, \phi_j^{(r,0)}, \theta, \phi)$
  (eqs. 21–23), exact identification with eq. (3)'s `risReflectionMatrix` via `index2DTo1D`,
  unitarity $\mathbf{\Sigma}_j^\dagger \mathbf{\Sigma}_j = \mathbf{I}_N$, coherent phase
  alignment achieving full array gain $N = N_1 N_2$, and the finite RIS reflection codebook
  $\mathcal{F}_j^{[\mathrm{RIS}]}$ of cardinality at most $W_1 W_2$ (eq. 24).
- **Section IV-C (Algorithm 2 Beam Scanning & Lemma 1, eq. 25, lines 453–498)**:
  - Contiguous sub-array grid bijection `subarrayToFullGrid` wiring the full planar array
    response `planarResponseVec` (eq. 8) to `bsSubarrayPlanarResponseVec`, and wiring
    `singleSubarrayAnalogMatrix` directly to `analogBeamformingMatrix` (eq. 1).
  - **Lemma 1** (`\label{th:2}`, lines 481–498): Full proof—both directly wired to eq. (1) and
    eq. (8) (`lemma1_eq1_eq8_subarray_invariant`) and for arbitrary inter-sub-array spacing
    $(\Delta_\alpha, \Delta_\beta)$—that the LoS beamforming gain
    $\|c_{k,0}^{(0)} \mathbf{a}_{\mathrm{BS}}^{(\alpha_0,\beta_0)}
    (\theta_{k,0}^{(t,0)}, \phi_{k,0}^{(t,0)}) \mathbf{F}_{A,l}(\theta, \phi)\|^2$ is
    invariant across all sub-arrays $l \in [1:L]$, justifying activating a single sub-array in
    Algorithm 2.
  - Algorithm 2: Reported BS and RIS beam-scanning SNRs
    $\mathrm{SNR}_k(i)$ and $\mathrm{SNR}_k^{[\mathrm{RIS}]}(j, i)$, nonnegativity, BS LoS
    sub-array invariance, and the exact $N^2 = (N_1 N_2)^2$ coherent RIS LoS power gain.
-/

public section

namespace Papers.arxiv_2303_11763

open scoped BigOperators ComplexConjugate Matrix

/-! ## Section IV-A: Analog Beamforming at the BS -/

/-- Phase angle of element $(m_1, m_2)$ in a sub-array deployed along axes $(\alpha_0, \beta_0)$
when steering toward elevation and azimuth angles $(\theta, \phi)$ (eq. 19, lines 394–401):
$$-\frac{2\pi}{\lambda}\left(m_1 \delta_{\alpha_0} \Psi^{\alpha_0}(\theta,\phi) +
  m_2 \delta_{\beta_0} \Psi^{\beta_0}(\theta,\phi)\right).$$ -/
noncomputable def bsSteeringPhase (α0 β0 : Axis) (lam δα δβ : ℝ) (θ φ : ℝ)
    (m₁ m₂ : ℕ) : ℝ :=
  -(2 * Real.pi / lam) *
    ((m₁ : ℝ) * δα * dirCosine α0 θ φ + (m₂ : ℝ) * δβ * dirCosine β0 θ φ)

theorem bsSteeringPhase_def (α0 β0 : Axis) (lam δα δβ : ℝ) (θ φ : ℝ) (m₁ m₂ : ℕ) :
    bsSteeringPhase α0 β0 lam δα δβ θ φ m₁ m₂ =
      -(2 * Real.pi / lam) *
        ((m₁ : ℝ) * δα * dirCosine α0 θ φ + (m₂ : ℝ) * δβ * dirCosine β0 θ φ) := by
  rfl

/-- Equation (19) (`\label{eq:12}`, Section IV-A, lines 394–401): The analog beamforming vector
$\mathbf{f}(\theta, \phi) \in \mathbb{C}^{M_1 M_2}$ of a BS sub-array of size
$M = M_1 M_2$ deployed along axes $(\alpha_0, \beta_0)$:
$$[\mathbf{f}(\theta,\phi)]_{(m_1,m_2)} =
  \frac{1}{\sqrt{M_1 M_2}}
  \exp\!\left(-\jmath \frac{2\pi}{\lambda}
    \left(m_1 \delta_{\alpha_0}\Psi^{\alpha_0}(\theta,\phi) +
          m_2 \delta_{\beta_0}\Psi^{\beta_0}(\theta,\phi)\right)\right).$$ -/
noncomputable def bsAnalogSteeringVec (α0 β0 : Axis) (lam δα δβ : ℝ)
    (M₁ M₂ : ℕ) (θ φ : ℝ) : Fin M₁ × Fin M₂ → ℂ :=
  fun m =>
    ((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) *
      cexp (bsSteeringPhase α0 β0 lam δα δβ θ φ m.1.val m.2.val)

theorem bsAnalogSteeringVec_def (α0 β0 : Axis) (lam δα δβ : ℝ) (M₁ M₂ : ℕ) (θ φ : ℝ) :
    bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ =
      fun m =>
        ((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (bsSteeringPhase α0 β0 lam δα δβ θ φ m.1.val m.2.val) := by
  rfl

theorem bsAnalogSteeringVec_apply (α0 β0 : Axis) (lam δα δβ : ℝ)
    (M₁ M₂ : ℕ) (θ φ : ℝ) (m : Fin M₁ × Fin M₂) :
    bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m =
      ((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        cexp (bsSteeringPhase α0 β0 lam δα δβ θ φ m.1.val m.2.val) := by
  rfl

/-- Explicit $yz$-plane formula for $\mathbf{f}(\theta, \phi)$ in equation (19)
(Section IV-A, lines 396–400; Section IV-C, line 486): when the sub-array is deployed in the
$yz$-plane ($\alpha_0 = y, \beta_0 = z$), the $(m_1, m_2)$-th element has phase
$-\frac{2\pi}{\lambda}(m_1 \delta_y \sin\theta \sin\phi + m_2 \delta_z \cos\theta)$. -/
theorem bsAnalogSteeringVec_yzPlane (lam δy δz : ℝ) (M₁ M₂ : ℕ) (θ φ : ℝ)
    (m : Fin M₁ × Fin M₂) :
    bsAnalogSteeringVec Axis.y Axis.z lam δy δz M₁ M₂ θ φ m =
      ((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        cexp (-(2 * Real.pi / lam) *
          ((m.1.val : ℝ) * δy * (Real.sin θ * Real.sin φ) +
           (m.2.val : ℝ) * δz * Real.cos θ)) := by
  rw [bsAnalogSteeringVec_apply, bsSteeringPhase_def, dirCosine_y, dirCosine_z]

/-- Each entry of $\mathbf{f}(\theta, \phi)$ is $\frac{1}{\sqrt{M_1 M_2}}$ times the complex
conjugate of the corresponding entry of the sub-array planar array response vector
$\mathbf{a}^{(\alpha_0,\beta_0)}(\theta, \phi)$. -/
theorem bsAnalogSteeringVec_eq_inv_sqrt_mul_star_planarResponseVec
    (α0 β0 : Axis) (lam δα δβ : ℝ) (M₁ M₂ : ℕ) (θ φ : ℝ) (m : Fin M₁ × Fin M₂) :
    bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m =
      ((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        star (planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ φ m) := by
  rw [bsAnalogSteeringVec_apply, bsSteeringPhase_def, planarResponseVec_apply, star_cexp]
  congr 2
  ring

/-- The sub-array analog steering vector $\mathbf{f}(\theta, \phi)$ has unit squared Euclidean
norm $\|\mathbf{f}(\theta, \phi)\|^2 = 1$ whenever $M_1, M_2 > 0$. -/
theorem vecNormSq_bsAnalogSteeringVec (α0 β0 : Axis) (lam δα δβ : ℝ)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (θ φ : ℝ) :
    vecNormSq (bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ) = 1 := by
  have hM : 0 < M₁ * M₂ := Nat.mul_pos hM₁ hM₂
  have hMpos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hM
  have hMne : ((M₁ * M₂ : ℕ) : ℝ) ≠ 0 := ne_of_gt hMpos
  rw [vecNormSq_def]
  have hterm : ∀ m : Fin M₁ × Fin M₂,
      ‖bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m‖ ^ 2 =
        1 / ((M₁ * M₂ : ℕ) : ℝ) := by
    intro m
    rw [bsAnalogSteeringVec_apply, norm_mul, norm_cexp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt (le_of_lt hMpos)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div_cancel hMne]

/-- When the sub-array analog steering vector $\mathbf{f}(\theta, \phi)$ is aligned with the
LoS direction $(\theta, \phi)$, the coherent inner product with the sub-array planar array
response vector $\mathbf{a}^{(\alpha_0,\beta_0)}(\theta, \phi)$ equals $\sqrt{M_1 M_2}$. -/
theorem bsAnalogSteeringVec_coherent_gain (α0 β0 : Axis) (lam δα δβ : ℝ)
    (M₁ M₂ : ℕ) (θ φ : ℝ) :
    (∑ m : Fin M₁ × Fin M₂,
      planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ φ m *
        bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m) =
      (Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℂ) := by
  simp_rw [bsAnalogSteeringVec_eq_inv_sqrt_mul_star_planarResponseVec]
  have hterm : ∀ m : Fin M₁ × Fin M₂,
      planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ φ m *
        (((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          star (planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ φ m)) =
      ((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) := by
    intro m
    rw [planarResponseVec_apply]
    set ψ := (2 * Real.pi / lam) *
      ((m.1.val : ℝ) * δα * dirCosine α0 θ φ + (m.2.val : ℝ) * δβ * dirCosine β0 θ φ)
    calc
      cexp ψ * (((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) * star (cexp ψ))
        = ((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) * (cexp ψ * star (cexp ψ)) := by
          ring
      _ = ((1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [cexp_mul_star_self, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  by_cases hM : M₁ * M₂ = 0
  · rcases Nat.mul_eq_zero.mp hM with rfl | rfl <;> simp
  · have hMpos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hsqrt : Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
    have hreal :
        ((M₁ * M₂ : ℕ) : ℝ) * (1 / Real.sqrt ((M₁ * M₂ : ℕ) : ℝ)) =
          Real.sqrt ((M₁ * M₂ : ℕ) : ℝ) := by
      rw [mul_one_div, div_eq_iff hsqrt, Real.mul_self_sqrt (le_of_lt hMpos)]
    exact_mod_cast hreal

/-- Equation (20) (`\label{eq:BS_coodebook}`, Section IV-A, lines 404–412):
The $i$-th analog beamforming codeword $\mathbf{f}^{[\mathrm{BS}]}(i)$ in the BS codebook
$\mathcal{F}^{[\mathrm{BS}]}$ generated by elevation angles
$\{\theta_1, \dots, \theta_{V_1}\}$ and azimuth angles $\{\phi_1, \dots, \phi_{V_2}\}$. -/
noncomputable def bsCodeword {V₁ V₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (i : Fin V₁ × Fin V₂) : Fin M₁ × Fin M₂ → ℂ :=
  bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ (θGrid i.1) (φGrid i.2)

theorem bsCodeword_def {V₁ V₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (i : Fin V₁ × Fin V₂) :
    bsCodeword (M₁ := M₁) (M₂ := M₂) α0 β0 lam δα δβ θGrid φGrid i =
      bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ (θGrid i.1) (φGrid i.2) := by
  rfl

theorem bsCodeword_apply {V₁ V₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (i : Fin V₁ × Fin V₂) (m : Fin M₁ × Fin M₂) :
    bsCodeword α0 β0 lam δα δβ θGrid φGrid i m =
      bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ (θGrid i.1) (φGrid i.2) m := by
  rfl

/-- Every BS analog beamforming codeword $\mathbf{f}^{[\mathrm{BS}]}(i)$ has unit squared
Euclidean norm whenever $M_1, M_2 > 0$. -/
theorem vecNormSq_bsCodeword {V₁ V₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (i : Fin V₁ × Fin V₂) :
    vecNormSq (bsCodeword (M₁ := M₁) (M₂ := M₂) α0 β0 lam δα δβ θGrid φGrid i) = 1 := by
  rw [bsCodeword_def]
  exact vecNormSq_bsAnalogSteeringVec α0 β0 lam δα δβ hM₁ hM₂ (θGrid i.1) (φGrid i.2)

/-- Equation (20) (`\label{eq:BS_coodebook}`, Section IV-A, line 407): The BS analog beamforming
codebook $\mathcal{F}^{[\mathrm{BS}]}$. -/
noncomputable def bsAnalogCodebook {V₁ V₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ) : Set (Fin M₁ × Fin M₂ → ℂ) :=
  Set.range (bsCodeword α0 β0 lam δα δβ θGrid φGrid)

theorem bsAnalogCodebook_def {V₁ V₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ) :
    bsAnalogCodebook (M₁ := M₁) (M₂ := M₂) α0 β0 lam δα δβ θGrid φGrid =
      Set.range (bsCodeword (M₁ := M₁) (M₂ := M₂) α0 β0 lam δα δβ θGrid φGrid) := by
  rfl

@[simp]
theorem mem_bsAnalogCodebook_iff {V₁ V₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (v : Fin M₁ × Fin M₂ → ℂ) :
    v ∈ bsAnalogCodebook α0 β0 lam δα δβ θGrid φGrid ↔
      ∃ i : Fin V₁ × Fin V₂, bsCodeword α0 β0 lam δα δβ θGrid φGrid i = v := by
  rfl

/-- Equation (20) (`\label{eq:BS_coodebook}`, Section IV-A, lines 404–412): Finite BS analog
beamforming codebook $\mathcal{F}^{[\mathrm{BS}]}$ as a `Finset` of codewords. -/
noncomputable def bsAnalogCodebookFinset {V₁ V₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ) (M₁ M₂ : ℕ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ) :
    Finset (Fin M₁ × Fin M₂ → ℂ) := by
  classical
  exact Finset.univ.image (bsCodeword (M₁ := M₁) (M₂ := M₂) α0 β0 lam δα δβ θGrid φGrid)

@[simp]
theorem mem_bsAnalogCodebookFinset_iff {V₁ V₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ) (M₁ M₂ : ℕ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (v : Fin M₁ × Fin M₂ → ℂ) :
    v ∈ bsAnalogCodebookFinset α0 β0 lam δα δβ M₁ M₂ θGrid φGrid ↔
      ∃ i : Fin V₁ × Fin V₂, bsCodeword α0 β0 lam δα δβ θGrid φGrid i = v := by
  classical
  simp [bsAnalogCodebookFinset]

/-- Cardinality bound for the BS analog beamforming codebook (Section IV-A, eq. 20, line 408):
$|\mathcal{F}^{[\mathrm{BS}]}| \le V_1 V_2$. -/
theorem card_bsAnalogCodebookFinset_le {V₁ V₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ) (M₁ M₂ : ℕ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ) :
    (bsAnalogCodebookFinset α0 β0 lam δα δβ M₁ M₂ θGrid φGrid).card ≤ V₁ * V₂ := by
  classical
  calc
    (bsAnalogCodebookFinset α0 β0 lam δα δβ M₁ M₂ θGrid φGrid).card
      ≤ (Finset.univ : Finset (Fin V₁ × Fin V₂)).card := Finset.card_image_le
    _ = V₁ * V₂ := by simp

/-- The finite BS analog codebook coincides as a set with `bsAnalogCodebook`. -/
theorem coe_bsAnalogCodebookFinset {V₁ V₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ) (M₁ M₂ : ℕ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ) :
    (bsAnalogCodebookFinset α0 β0 lam δα δβ M₁ M₂ θGrid φGrid :
        Set (Fin M₁ × Fin M₂ → ℂ)) =
      bsAnalogCodebook α0 β0 lam δα δβ θGrid φGrid := by
  classical
  simp [bsAnalogCodebookFinset, bsAnalogCodebook_def]

/-! ## Section IV-B: RIS Reflection Procedure and Coherent Phase Alignment -/

/-- Equations (21)–(23) (`\label{eq:22}`–`\label{eq:24}`, Section IV-B, lines 418–436): The phase
reflection coefficient $\sigma_{j,n}(\theta_j^{(r,0)}, \phi_j^{(r,0)}, \theta, \phi)$ for
reflection element $n = (n_1, n_2)$ of RIS $j$ deployed along axes $(\alpha_j, \beta_j)$ (eq. 21,
with $\Psi^{\alpha_j}$ in eq. 22 and $\Psi^{(r,\alpha_j)}$ in eq. 23), designed to reflect an
incoming LoS wave from direction $(\theta_j^{(r,0)}, \phi_j^{(r,0)})$ toward direction
$(\theta, \phi)$:
$$\sigma_{j,n}\!\left(\theta_j^{(r,0)}, \phi_j^{(r,0)}, \theta, \phi\right) =
  -\frac{2\pi}{\lambda}\Big[
    \delta_\alpha n_1 \left(\Psi^{\alpha_j}(\theta,\phi) +
      \Psi^{(r,\alpha_j)}(\theta_j^{(r,0)},\phi_j^{(r,0)})\right) +
    \delta_\beta n_2 \left(\Psi^{\beta_j}(\theta,\phi) +
      \Psi^{(r,\beta_j)}(\theta_j^{(r,0)},\phi_j^{(r,0)})\right)
  \Big].$$ -/
noncomputable def risPhaseCoeff (αj βj : Axis) (lam δα δβ : ℝ)
    (θr0 φr0 θ φ : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  -(2 * Real.pi / lam) *
    (δα * (n₁ : ℝ) * (dirCosine αj θ φ + dirCosine αj θr0 φr0) +
     δβ * (n₂ : ℝ) * (dirCosine βj θ φ + dirCosine βj θr0 φr0))

theorem risPhaseCoeff_def (αj βj : Axis) (lam δα δβ : ℝ)
    (θr0 φr0 θ φ : ℝ) (n₁ n₂ : ℕ) :
    risPhaseCoeff αj βj lam δα δβ θr0 φr0 θ φ n₁ n₂ =
      -(2 * Real.pi / lam) *
        (δα * (n₁ : ℝ) * (dirCosine αj θ φ + dirCosine αj θr0 φr0) +
         δβ * (n₂ : ℝ) * (dirCosine βj θ φ + dirCosine βj θr0 φr0)) := by
  rfl

/-- Diagonal reflection matrix $\mathbf{\Sigma}_j(\theta_j^{(r,0)}, \phi_j^{(r,0)}, \theta, \phi)$
of RIS $j$ constructed from the phase reflection coefficients in equation (21)
(Section IV-B, line 437). -/
noncomputable def risSteeredReflectionMatrix {N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 θ φ : ℝ) :
    Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ :=
  Matrix.diagonal (fun n => cexp (risPhaseCoeff αj βj lam δα δβ θr0 φr0 θ φ n.1.val n.2.val))

theorem risSteeredReflectionMatrix_def {N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 θ φ : ℝ) :
    risSteeredReflectionMatrix (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ θr0 φr0 θ φ =
      Matrix.diagonal
        (fun n => cexp (risPhaseCoeff αj βj lam δα δβ θr0 φr0 θ φ n.1.val n.2.val)) := by
  rfl

@[simp]
theorem risSteeredReflectionMatrix_apply {N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 θ φ : ℝ)
    (n₁ n₂ : Fin N₁ × Fin N₂) :
    risSteeredReflectionMatrix αj βj lam δα δβ θr0 φr0 θ φ n₁ n₂ =
      if n₁ = n₂ then
        cexp (risPhaseCoeff αj βj lam δα δβ θr0 φr0 θ φ n₁.1.val n₁.2.val)
      else 0 := by
  simp [risSteeredReflectionMatrix_def, Matrix.diagonal_apply]

/-- Entrywise identification of `risSteeredReflectionMatrix` (Section IV-B) with eq. (3)'s
`risReflectionMatrix` from `NetworkAndChannel.lean` via the 2D-to-1D bijection
`index2DTo1D N₁ N₂`. -/
theorem risSteeredReflectionMatrix_eq_risReflectionMatrix_apply {N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 θ φ : ℝ)
    (n₁ n₂ : Fin N₁ × Fin N₂) :
    risSteeredReflectionMatrix αj βj lam δα δβ θr0 φr0 θ φ n₁ n₂ =
      risReflectionMatrix
        (fun idx : Fin (N₁ * N₂) =>
          let n := (index2DTo1D N₁ N₂).symm idx
          risPhaseCoeff αj βj lam δα δβ θr0 φr0 θ φ n.1.val n.2.val)
        (index2DTo1D N₁ N₂ n₁) (index2DTo1D N₁ N₂ n₂) := by
  simp only [risSteeredReflectionMatrix_apply, risReflectionMatrix_apply, Equiv.apply_eq_iff_eq,
    Equiv.symm_apply_apply]

/-- Matrix-level reindexing identity: `risSteeredReflectionMatrix` is literally eq. (3)'s
`risReflectionMatrix` reindexed onto the 2D RIS grid `Fin N₁ × Fin N₂` via `index2DTo1D`. -/
theorem risSteeredReflectionMatrix_eq_reindex_risReflectionMatrix {N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 θ φ : ℝ) :
    risSteeredReflectionMatrix (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ θr0 φr0 θ φ =
      Matrix.reindex (index2DTo1D N₁ N₂).symm (index2DTo1D N₁ N₂).symm
        (risReflectionMatrix
          (fun idx : Fin (N₁ * N₂) =>
            let n := (index2DTo1D N₁ N₂).symm idx
            risPhaseCoeff αj βj lam δα δβ θr0 φr0 θ φ n.1.val n.2.val)) := by
  ext n₁ n₂
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  exact risSteeredReflectionMatrix_eq_risReflectionMatrix_apply
    αj βj lam δα δβ θr0 φr0 θ φ n₁ n₂

/-- Unitarity of the steered RIS reflection matrix (Section II-A eq. 3 & Section IV-B eq. 21):
$\mathbf{\Sigma}_j(\theta_j^{(r,0)}, \phi_j^{(r,0)}, \theta, \phi)^\dagger
 \mathbf{\Sigma}_j(\theta_j^{(r,0)}, \phi_j^{(r,0)}, \theta, \phi) = \mathbf{I}_N$. -/
theorem risSteeredReflectionMatrix_conjTranspose_mul_self {N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 θ φ : ℝ) :
    (risSteeredReflectionMatrix (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ θr0 φr0 θ φ)ᴴ *
      risSteeredReflectionMatrix αj βj lam δα δβ θr0 φr0 θ φ = 1 := by
  ext n₁ n₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, risSteeredReflectionMatrix_apply,
    Matrix.one_apply]
  by_cases h : n₁ = n₂
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single n₁]
    · simp only [↓reduceIte]
      exact star_cexp_mul_self _
    · intro n _ hn
      simp [hn]
    · intro hn₁
      exact (hn₁ (Finset.mem_univ n₁)).elim
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro n _
    by_cases h1 : n = n₁
    · subst h1
      simp [h]
    · simp [h1]

/-- Elementwise coherent phase cancellation at RIS $j$ (Section IV-B, lines 416–421):
When the RIS steering angles $(\theta, \phi)$ match the RIS--user LoS angles
$(\theta_{k,j}^{(t,0)}, \phi_{k,j}^{(t,0)})$, the phase reflection coefficient
$\sigma_{j,n}(\theta_j^{(r,0)}, \phi_j^{(r,0)}, \theta_{k,j}^{(t,0)}, \phi_{k,j}^{(t,0)})$
in equation (21) cancels the sum of the outgoing RIS--user LoS phase and incoming BS--RIS LoS
phase at every reflection element $n = (n_1, n_2)$. -/
theorem risPhaseCoeff_coherent_element {N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 θt0 φt0 : ℝ)
    (n : Fin N₁ × Fin N₂) :
    planarResponseVec αj βj lam δα δβ N₁ N₂ θt0 φt0 n *
      cexp (risPhaseCoeff αj βj lam δα δβ θr0 φr0 θt0 φt0 n.1.val n.2.val) *
      planarResponseVec αj βj lam δα δβ N₁ N₂ θr0 φr0 n = 1 := by
  rw [planarResponseVec_apply, planarResponseVec_apply, risPhaseCoeff_def]
  rw [← cexp_add, ← cexp_add]
  convert cexp_zero using 2
  ring

/-- Coherent RIS reflection array gain theorem (Section IV-B, lines 416–437):
Under the phase reflection matrix
$\mathbf{\Sigma}_j(\theta_j^{(r,0)}, \phi_j^{(r,0)}, \theta_{k,j}^{(t,0)}, \phi_{k,j}^{(t,0)})$
of equation (21), the cascade of the RIS--user LoS array response vector and the BS--RIS LoS
array response vector coherently sums to the total number of reflection elements
$N = N_1 N_2$. -/
theorem risSteeredReflectionMatrix_coherent_gain {N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 θt0 φt0 : ℝ) :
    (∑ n₁ : Fin N₁ × Fin N₂, ∑ n₂ : Fin N₁ × Fin N₂,
      planarResponseVec αj βj lam δα δβ N₁ N₂ θt0 φt0 n₁ *
        risSteeredReflectionMatrix αj βj lam δα δβ θr0 φr0 θt0 φt0 n₁ n₂ *
        planarResponseVec αj βj lam δα δβ N₁ N₂ θr0 φr0 n₂) =
      ((N₁ * N₂ : ℕ) : ℂ) := by
  have hinner : ∀ n₁ : Fin N₁ × Fin N₂,
      (∑ n₂ : Fin N₁ × Fin N₂,
        planarResponseVec αj βj lam δα δβ N₁ N₂ θt0 φt0 n₁ *
          risSteeredReflectionMatrix αj βj lam δα δβ θr0 φr0 θt0 φt0 n₁ n₂ *
          planarResponseVec αj βj lam δα δβ N₁ N₂ θr0 φr0 n₂) = 1 := by
    intro n₁
    rw [Finset.sum_eq_single n₁]
    · simp only [risSteeredReflectionMatrix_apply, ↓reduceIte]
      exact risPhaseCoeff_coherent_element αj βj lam δα δβ θr0 φr0 θt0 φt0 n₁
    · intro n₂ _ hn₂
      have hne : n₁ ≠ n₂ := Ne.symm hn₂
      simp [hne]
    · intro hn₁
      exact (hn₁ (Finset.mem_univ n₁)).elim
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp

/-- Equation (24) (`\label{eq:ris_codebook}`, Section IV-B, lines 441–446):
The $i$-th reflection matrix codeword $\mathbf{F}_j^{[\mathrm{RIS}]}(i)$ in the reflection
codebook $\mathcal{F}_j^{[\mathrm{RIS}]}$ of RIS $j$. -/
noncomputable def risCodeword {W₁ W₂ N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ)
    (i : Fin W₁ × Fin W₂) :
    Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ :=
  risSteeredReflectionMatrix αj βj lam δα δβ θr0 φr0 (θGrid i.1) (φGrid i.2)

theorem risCodeword_def {W₁ W₂ N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ)
    (i : Fin W₁ × Fin W₂) :
    risCodeword (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ θr0 φr0 θGrid φGrid i =
      risSteeredReflectionMatrix αj βj lam δα δβ θr0 φr0 (θGrid i.1) (φGrid i.2) := by
  rfl

/-- Every RIS reflection matrix codeword $\mathbf{F}_j^{[\mathrm{RIS}]}(i)$ is unitary:
$(\mathbf{F}_j^{[\mathrm{RIS}]}(i))^\dagger \mathbf{F}_j^{[\mathrm{RIS}]}(i) = \mathbf{I}_N$. -/
theorem risCodeword_conjTranspose_mul_self {W₁ W₂ N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ)
    (i : Fin W₁ × Fin W₂) :
    (risCodeword (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ θr0 φr0 θGrid φGrid i)ᴴ *
      risCodeword αj βj lam δα δβ θr0 φr0 θGrid φGrid i = 1 := by
  rw [risCodeword_def]
  exact risSteeredReflectionMatrix_conjTranspose_mul_self
    αj βj lam δα δβ θr0 φr0 (θGrid i.1) (φGrid i.2)

/-- Equation (24) (`\label{eq:ris_codebook}`, Section IV-B, line 442): The RIS reflection
codebook $\mathcal{F}_j^{[\mathrm{RIS}]}$ of RIS $j$. -/
noncomputable def risReflectionCodebook {W₁ W₂ N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ) :
    Set (Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ) :=
  Set.range (risCodeword αj βj lam δα δβ θr0 φr0 θGrid φGrid)

theorem risReflectionCodebook_def {W₁ W₂ N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ) :
    risReflectionCodebook (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ θr0 φr0 θGrid φGrid =
      Set.range (risCodeword (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ θr0 φr0 θGrid φGrid) := by
  rfl

@[simp]
theorem mem_risReflectionCodebook_iff {W₁ W₂ N₁ N₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ)
    (S : Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ) :
    S ∈ risReflectionCodebook αj βj lam δα δβ θr0 φr0 θGrid φGrid ↔
      ∃ i : Fin W₁ × Fin W₂,
        risCodeword αj βj lam δα δβ θr0 φr0 θGrid φGrid i = S := by
  rfl

/-- Equation (24) (`\label{eq:ris_codebook}`, Section IV-B, lines 441–446): Finite RIS
reflection codebook $\mathcal{F}_j^{[\mathrm{RIS}]}$ as a `Finset` of reflection matrices. -/
noncomputable def risReflectionCodebookFinset {W₁ W₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (N₁ N₂ : ℕ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ) :
    Finset (Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ) := by
  classical
  exact Finset.univ.image
    (risCodeword (N₁ := N₁) (N₂ := N₂) αj βj lam δα δβ θr0 φr0 θGrid φGrid)

@[simp]
theorem mem_risReflectionCodebookFinset_iff {W₁ W₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (N₁ N₂ : ℕ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ)
    (S : Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ) :
    S ∈ risReflectionCodebookFinset αj βj lam δα δβ N₁ N₂ θr0 φr0 θGrid φGrid ↔
      ∃ i : Fin W₁ × Fin W₂,
        risCodeword αj βj lam δα δβ θr0 φr0 θGrid φGrid i = S := by
  classical
  simp [risReflectionCodebookFinset]

/-- Cardinality bound for the RIS reflection codebook (Section IV-B, eq. 24, line 443):
$|\mathcal{F}_j^{[\mathrm{RIS}]}| \le W_1 W_2$. -/
theorem card_risReflectionCodebookFinset_le {W₁ W₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (N₁ N₂ : ℕ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ) :
    (risReflectionCodebookFinset αj βj lam δα δβ N₁ N₂ θr0 φr0 θGrid φGrid).card ≤
      W₁ * W₂ := by
  classical
  calc
    (risReflectionCodebookFinset αj βj lam δα δβ N₁ N₂ θr0 φr0 θGrid φGrid).card
      ≤ (Finset.univ : Finset (Fin W₁ × Fin W₂)).card := Finset.card_image_le
    _ = W₁ * W₂ := by simp

/-- The finite RIS reflection codebook coincides as a set with `risReflectionCodebook`. -/
theorem coe_risReflectionCodebookFinset {W₁ W₂ : ℕ}
    (αj βj : Axis) (lam δα δβ : ℝ) (N₁ N₂ : ℕ) (θr0 φr0 : ℝ)
    (θGrid : Fin W₁ → ℝ) (φGrid : Fin W₂ → ℝ) :
    (risReflectionCodebookFinset αj βj lam δα δβ N₁ N₂ θr0 φr0 θGrid φGrid :
        Set (Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℂ)) =
      risReflectionCodebook αj βj lam δα δβ θr0 φr0 θGrid φGrid := by
  classical
  simp [risReflectionCodebookFinset, risReflectionCodebook_def]

/-! ## Section IV-C: Algorithm 2 Beam Scanning and Lemma 1 (Sub-Array Shift Invariance) -/

/-- The full BS 2D planar array response vector
$\mathbf{a}_{\mathrm{BS}}^{(\alpha_0,\beta_0)}(\theta, \phi)$ decomposed across the $L = L_1 L_2$
sub-arrays $l = (l_1, l_2)$ and $M = M_1 M_2$ antenna elements $m = (m_1, m_2)$ per sub-array
(Section II-A, lines 158–166; Section IV-C, Lemma 1 proof, eq. 25 / `\label{eq:29}`).
Here $(\Delta_{\alpha_0}, \Delta_{\beta_0})$ denotes the inter-sub-array displacement along axes
$(\alpha_0, \beta_0)$ (for instance $\Delta_{\alpha_0} = \delta_{\alpha_0}$ as written in eq. 25,
or $\Delta_{\alpha_0} = M_1 \delta_{\alpha_0}$ for contiguous sub-arrays). -/
noncomputable def bsSubarrayPlanarResponseVec {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam Δα Δβ δα δβ : ℝ) (θ0 φ0 : ℝ) :
    (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂) → ℂ :=
  fun lm =>
    cexp ((2 * Real.pi / lam) *
      (((lm.1.1.val : ℝ) * Δα + (lm.2.1.val : ℝ) * δα) * dirCosine α0 θ0 φ0 +
       ((lm.1.2.val : ℝ) * Δβ + (lm.2.2.val : ℝ) * δβ) * dirCosine β0 θ0 φ0))

theorem bsSubarrayPlanarResponseVec_def {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam Δα Δβ δα δβ : ℝ) (θ0 φ0 : ℝ) :
    bsSubarrayPlanarResponseVec (L₁ := L₁) (L₂ := L₂) (M₁ := M₁) (M₂ := M₂)
        α0 β0 lam Δα Δβ δα δβ θ0 φ0 =
      fun lm =>
        cexp ((2 * Real.pi / lam) *
          (((lm.1.1.val : ℝ) * Δα + (lm.2.1.val : ℝ) * δα) * dirCosine α0 θ0 φ0 +
           ((lm.1.2.val : ℝ) * Δβ + (lm.2.2.val : ℝ) * δβ) * dirCosine β0 θ0 φ0)) := by
  rfl

theorem bsSubarrayPlanarResponseVec_apply {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam Δα Δβ δα δβ : ℝ) (θ0 φ0 : ℝ)
    (lm : (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂)) :
    bsSubarrayPlanarResponseVec α0 β0 lam Δα Δβ δα δβ θ0 φ0 lm =
      cexp ((2 * Real.pi / lam) *
        (((lm.1.1.val : ℝ) * Δα + (lm.2.1.val : ℝ) * δα) * dirCosine α0 θ0 φ0 +
         ((lm.1.2.val : ℝ) * Δβ + (lm.2.2.val : ℝ) * δβ) * dirCosine β0 θ0 φ0)) := by
  rfl

/-- Sub-array spatial translation phase offset
$\Phi_l(\theta_0, \phi_0) = \frac{2\pi}{\lambda}
(l_1 \Delta_{\alpha_0}\Psi^{\alpha_0}(\theta_0,\phi_0) +
l_2 \Delta_{\beta_0}\Psi^{\beta_0}(\theta_0,\phi_0))$ for sub-array $l = (l_1, l_2)$
(eq. 25 / `\label{eq:29}`, line 492). -/
noncomputable def bsSubarrayPhaseOffset {L₁ L₂ : ℕ}
    (α0 β0 : Axis) (lam Δα Δβ : ℝ) (θ0 φ0 : ℝ) (l : Fin L₁ × Fin L₂) : ℝ :=
  (2 * Real.pi / lam) *
    ((l.1.val : ℝ) * Δα * dirCosine α0 θ0 φ0 +
     (l.2.val : ℝ) * Δβ * dirCosine β0 θ0 φ0)

theorem bsSubarrayPhaseOffset_def {L₁ L₂ : ℕ}
    (α0 β0 : Axis) (lam Δα Δβ : ℝ) (θ0 φ0 : ℝ) (l : Fin L₁ × Fin L₂) :
    bsSubarrayPhaseOffset α0 β0 lam Δα Δβ θ0 φ0 l =
      (2 * Real.pi / lam) *
        ((l.1.val : ℝ) * Δα * dirCosine α0 θ0 φ0 +
         (l.2.val : ℝ) * Δβ * dirCosine β0 θ0 φ0) := by
  rfl

/-- Contiguous planar sub-array grid bijection mapping sub-array coordinate
$(l_1, l_2) \in \mathrm{Fin}\,L_1 \times \mathrm{Fin}\,L_2$ and local element coordinate
$(m_1, m_2) \in \mathrm{Fin}\,M_1 \times \mathrm{Fin}\,M_2$ to the full BS planar array coordinate
$(l_1 M_1 + m_1, l_2 M_2 + m_2) \in \mathrm{Fin}(L_1 M_1) \times \mathrm{Fin}(L_2 M_2)$
(Section II-A, lines 158–166). -/
def subarrayToFullGrid (L₁ L₂ M₁ M₂ : ℕ) :
    (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂) ≃ Fin (L₁ * M₁) × Fin (L₂ * M₂) :=
  (Equiv.prodProdProdComm (Fin L₁) (Fin L₂) (Fin M₁) (Fin M₂)).trans
    (Equiv.prodCongr (index2DTo1D L₁ M₁) (index2DTo1D L₂ M₂))

theorem subarrayToFullGrid_def (L₁ L₂ M₁ M₂ : ℕ) :
    subarrayToFullGrid L₁ L₂ M₁ M₂ =
      (Equiv.prodProdProdComm (Fin L₁) (Fin L₂) (Fin M₁) (Fin M₂)).trans
        (Equiv.prodCongr (index2DTo1D L₁ M₁) (index2DTo1D L₂ M₂)) := by
  rfl

@[simp]
theorem subarrayToFullGrid_fst_val (L₁ L₂ M₁ M₂ : ℕ)
    (l : Fin L₁ × Fin L₂) (m : Fin M₁ × Fin M₂) :
    (subarrayToFullGrid L₁ L₂ M₁ M₂ (l, m)).1.val = l.1.val * M₁ + m.1.val := by
  rw [subarrayToFullGrid_def]
  exact index2DTo1D_formula L₁ M₁ (l.1, m.1)

@[simp]
theorem subarrayToFullGrid_snd_val (L₁ L₂ M₁ M₂ : ℕ)
    (l : Fin L₁ × Fin L₂) (m : Fin M₁ × Fin M₂) :
    (subarrayToFullGrid L₁ L₂ M₁ M₂ (l, m)).2.val = l.2.val * M₂ + m.2.val := by
  rw [subarrayToFullGrid_def]
  exact index2DTo1D_formula L₂ M₂ (l.2, m.2)

/-- Exact identification of the full BS planar array response vector `planarResponseVec` (eq. 8)
evaluated at `subarrayToFullGrid (l, m)` with `bsSubarrayPlanarResponseVec` at contiguous
inter-sub-array spacing $(\Delta_\alpha, \Delta_\beta) = (M_1 \delta_\alpha, M_2 \delta_\beta)$. -/
theorem planarResponseVec_subarrayToFullGrid {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ) (θ0 φ0 : ℝ)
    (l : Fin L₁ × Fin L₂) (m : Fin M₁ × Fin M₂) :
    planarResponseVec α0 β0 lam δα δβ (L₁ * M₁) (L₂ * M₂) θ0 φ0
      (subarrayToFullGrid L₁ L₂ M₁ M₂ (l, m)) =
      bsSubarrayPlanarResponseVec α0 β0 lam
        ((M₁ : ℝ) * δα) ((M₂ : ℝ) * δβ) δα δβ θ0 φ0 (l, m) := by
  rw [planarResponseVec_apply, bsSubarrayPlanarResponseVec_apply,
    subarrayToFullGrid_fst_val, subarrayToFullGrid_snd_val]
  congr 1
  push_cast
  ring

/-- Factorization step in the proof of Lemma 1 (eq. 25 / `\label{eq:29}`, lines 489–494):
The array response of sub-array $l = (l_1, l_2)$ at local element $m = (m_1, m_2)$ equals the
unit-modulus sub-array phase factor $e^{\jmath \Phi_l(\theta_0, \phi_0)}$ times the base
sub-array planar response vector $\mathbf{a}^{(\alpha_0,\beta_0)}(\theta_0, \phi_0)_m$. -/
theorem bsSubarrayPlanarResponseVec_eq_phase_mul {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam Δα Δβ δα δβ : ℝ) (θ0 φ0 : ℝ)
    (l : Fin L₁ × Fin L₂) (m : Fin M₁ × Fin M₂) :
    bsSubarrayPlanarResponseVec α0 β0 lam Δα Δβ δα δβ θ0 φ0 (l, m) =
      cexp (bsSubarrayPhaseOffset α0 β0 lam Δα Δβ θ0 φ0 l) *
        planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ0 φ0 m := by
  rw [bsSubarrayPlanarResponseVec_apply, bsSubarrayPhaseOffset_def,
    planarResponseVec_apply, ← cexp_add]
  congr 1
  ring

/-- Per-sub-array vector family assigning $\mathbf{f}_{A,l'} = \mathbf{f}$ for $l' = l$ and
$\mathbf{f}_{A,l'} = \mathbf{0}$ for $l' \neq l$ (Section IV-C, Lemma 1, line 482). -/
def singleSubarrayVec {L M : ℕ} (l : Fin L) (f : Fin M → ℂ) : Fin L → Fin M → ℂ :=
  fun l' => if l' = l then f else 0

theorem singleSubarrayVec_def {L M : ℕ} (l : Fin L) (f : Fin M → ℂ) :
    singleSubarrayVec l f = fun l' => if l' = l then f else 0 := by
  rfl

@[simp]
theorem singleSubarrayVec_apply {L M : ℕ} (l : Fin L) (f : Fin M → ℂ)
    (l' : Fin L) (m : Fin M) :
    singleSubarrayVec l f l' m = if l' = l then f m else 0 := by
  by_cases h : l' = l <;> simp [singleSubarrayVec_def, h]

/-- Single-sub-array analog beamforming matrix $\mathbf{F}_{A,l}(\theta, \phi)$ from Lemma 1
(Section IV-C, line 482): $\mathbf{F}_A$ in equation (1) when sub-array $l' = l$ is set to
$\mathbf{f}_{A,l'} = \mathbf{f}(\theta, \phi)$ and all other sub-arrays $l' \neq l$ are set to
$\mathbf{0}$. -/
def singleSubarrayAnalogMatrix {ιL ιM : Type*} [DecidableEq ιL]
    (l : ιL) (f : ιM → ℂ) : Matrix (ιL × ιM) ιL ℂ :=
  fun lm l' => if lm.1 = l ∧ l' = l then f lm.2 else 0

theorem singleSubarrayAnalogMatrix_def {ιL ιM : Type*} [DecidableEq ιL]
    (l : ιL) (f : ιM → ℂ) :
    singleSubarrayAnalogMatrix l f = fun lm l' => if lm.1 = l ∧ l' = l then f lm.2 else 0 := by
  rfl

@[simp]
theorem singleSubarrayAnalogMatrix_apply {ιL ιM : Type*} [DecidableEq ιL]
    (l : ιL) (f : ιM → ℂ) (lm : ιL × ιM) (l' : ιL) :
    singleSubarrayAnalogMatrix l f lm l' = if lm.1 = l ∧ l' = l then f lm.2 else 0 := by
  rfl

/-- Direct entrywise wiring of `singleSubarrayAnalogMatrix` to eq. (1)'s
`analogBeamformingMatrix` from `NetworkAndChannel.lean`. -/
theorem analogBeamformingMatrix_singleSubarrayVec_apply {L M : ℕ}
    (l : Fin L) (f : Fin M → ℂ) (lm : Fin L × Fin M) (l' : Fin L) :
    analogBeamformingMatrix (singleSubarrayVec l f) lm l' =
      singleSubarrayAnalogMatrix l f lm l' := by
  rw [analogBeamformingMatrix_apply, singleSubarrayAnalogMatrix_apply]
  by_cases h1 : lm.1 = l'
  · subst h1
    by_cases h2 : lm.1 = l <;> simp [h2]
  · have hnot : ¬ (lm.1 = l ∧ l' = l) := fun ⟨ha, hb⟩ => h1 (ha.trans hb.symm)
    simp [h1, hnot]

/-- Direct matrix equality between eq. (1)'s `analogBeamformingMatrix` evaluated on
`singleSubarrayVec l f` and `singleSubarrayAnalogMatrix l f`. -/
theorem analogBeamformingMatrix_singleSubarrayVec {L M : ℕ}
    (l : Fin L) (f : Fin M → ℂ) :
    analogBeamformingMatrix (singleSubarrayVec l f) = singleSubarrayAnalogMatrix l f := by
  ext lm l'
  exact analogBeamformingMatrix_singleSubarrayVec_apply l f lm l'

/-- Product of a BS row vector $\mathbf{h} \in \mathbb{C}^{1 \times LM}$ with a BS analog
beamforming matrix $\mathbf{F}_A \in \mathbb{C}^{LM \times L}$. -/
def rowMulAnalogMatrix {ιL ιM : Type*} [Fintype ιL] [Fintype ιM]
    (h : ιL × ιM → ℂ) (FA : Matrix (ιL × ιM) ιL ℂ) : ιL → ℂ :=
  fun l' => ∑ lm : ιL × ιM, h lm * FA lm l'

theorem rowMulAnalogMatrix_def {ιL ιM : Type*} [Fintype ιL] [Fintype ιM]
    (h : ιL × ιM → ℂ) (FA : Matrix (ιL × ιM) ιL ℂ) :
    rowMulAnalogMatrix h FA = fun l' => ∑ lm : ιL × ιM, h lm * FA lm l' := by
  rfl

@[simp]
theorem rowMulAnalogMatrix_apply {ιL ιM : Type*} [Fintype ιL] [Fintype ιM]
    (h : ιL × ιM → ℂ) (FA : Matrix (ιL × ιM) ιL ℂ) (l' : ιL) :
    rowMulAnalogMatrix h FA l' = ∑ lm : ιL × ιM, h lm * FA lm l' := by
  rfl

/-- When only sub-array $l$ is activated via $\mathbf{F}_{A,l}(\theta, \phi)$, the $l'$-th output
component of $\mathbf{h}\mathbf{F}_{A,l}(\theta, \phi)$ is $\sum_{m} h_{(l,m)} f_m$ for
$l' = l$ and $0$ for $l' \neq l$ (eq. 25 / `\label{eq:29}`, lines 489–494). -/
theorem rowMul_singleSubarrayAnalogMatrix_apply {ιL ιM : Type*} [Fintype ιL] [Fintype ιM]
    [DecidableEq ιL] (h : ιL × ιM → ℂ) (l : ιL) (f : ιM → ℂ) (l' : ιL) :
    rowMulAnalogMatrix h (singleSubarrayAnalogMatrix l f) l' =
      if l' = l then ∑ m : ιM, h (l, m) * f m else 0 := by
  rw [rowMulAnalogMatrix_apply, Fintype.sum_prod_type]
  by_cases hl' : l' = l
  · subst hl'
    simp only [singleSubarrayAnalogMatrix_apply, and_true, ↓reduceIte]
    rw [Finset.sum_eq_single l']
    · simp
    · intro l'' _ hl''
      simp [hl'']
    · intro hl'
      exact (hl' (Finset.mem_univ l')).elim
  · simp only [singleSubarrayAnalogMatrix_apply, hl', and_false, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]

/-- The squared Euclidean norm of $\mathbf{h}\mathbf{F}_{A,l}(\theta, \phi)$ equals the squared
modulus of the single active sub-array inner product $|\sum_m h_{(l,m)} f_m|^2$. -/
theorem vecNormSq_rowMul_singleSubarrayAnalogMatrix {ιL ιM : Type*} [Fintype ιL] [Fintype ιM]
    [DecidableEq ιL] (h : ιL × ιM → ℂ) (l : ιL) (f : ιM → ℂ) :
    vecNormSq (rowMulAnalogMatrix h (singleSubarrayAnalogMatrix l f)) =
      ‖∑ m : ιM, h (l, m) * f m‖ ^ 2 := by
  rw [vecNormSq_def]
  simp_rw [rowMul_singleSubarrayAnalogMatrix_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    simp [hl']
  · intro hl
    exact (hl (Finset.mem_univ l)).elim

/-- **Lemma 1** (`\label{th:2}`, Section IV-C, lines 481–498):
Denote $\mathbf{F}_{A,l}(\theta, \phi)$ as $\mathbf{F}_A$ when
$\mathbf{f}_{A,l'} = \mathbf{f}(\theta, \phi)$ for $l' = l$ and $\mathbf{f}_{A,l'} = \mathbf{0}$
otherwise in equation (1). Then, for any arbitrary $\theta$ and $\phi$,
$$\|c_{k,0}^{(0)} \mathbf{a}_{\mathrm{BS}}^{(\alpha_0,\beta_0)}
  (\theta_{k,0}^{(t,0)}, \phi_{k,0}^{(t,0)}) \mathbf{F}_{A,l}(\theta, \phi)\|^2$$
is the same for all sub-arrays $l \in [1:L]$ (and in particular equals the value at the first
sub-array, justifying activating only the first sub-array in Algorithm 2, Lines 2 and 7). -/
theorem lemma1_subarray_los_norm_sq_eq {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam Δα Δβ δα δβ : ℝ)
    (ck0 : ℂ) (θ0 φ0 θ φ : ℝ)
    (l : Fin L₁ × Fin L₂) :
    vecNormSq
      (rowMulAnalogMatrix
        (fun lm => ck0 * bsSubarrayPlanarResponseVec α0 β0 lam Δα Δβ δα δβ θ0 φ0 lm)
        (singleSubarrayAnalogMatrix l (bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ))) =
      ‖ck0 * ∑ m : Fin M₁ × Fin M₂,
        planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ0 φ0 m *
          bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m‖ ^ 2 := by
  rw [vecNormSq_rowMul_singleSubarrayAnalogMatrix]
  have hfactor :
      (∑ m : Fin M₁ × Fin M₂,
        (ck0 * bsSubarrayPlanarResponseVec α0 β0 lam Δα Δβ δα δβ θ0 φ0 (l, m)) *
          bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m) =
      cexp (bsSubarrayPhaseOffset α0 β0 lam Δα Δβ θ0 φ0 l) *
        (ck0 * ∑ m : Fin M₁ × Fin M₂,
          planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ0 φ0 m *
            bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m) := by
    simp_rw [bsSubarrayPlanarResponseVec_eq_phase_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hfactor, norm_mul, norm_cexp, one_mul]

/-- **Lemma 1 (Sub-array invariance across any two sub-arrays $l, l' \in [1:L]$)**
(`\label{th:2}`, Section IV-C, lines 481–498):
For any sub-arrays $l, l' \in \mathrm{Fin}\,L_1 \times \mathrm{Fin}\,L_2$ and any steering angles
$(\theta, \phi)$, activating sub-array $l$ yields the exact same LoS beamforming power as
activating sub-array $l'$. -/
theorem lemma1_subarray_los_norm_sq_invariant {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam Δα Δβ δα δβ : ℝ)
    (ck0 : ℂ) (θ0 φ0 θ φ : ℝ)
    (l l' : Fin L₁ × Fin L₂) :
    vecNormSq
      (rowMulAnalogMatrix
        (fun lm => ck0 * bsSubarrayPlanarResponseVec α0 β0 lam Δα Δβ δα δβ θ0 φ0 lm)
        (singleSubarrayAnalogMatrix l (bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ))) =
    vecNormSq
      (rowMulAnalogMatrix
        (fun lm => ck0 * bsSubarrayPlanarResponseVec α0 β0 lam Δα Δβ δα δβ θ0 φ0 lm)
        (singleSubarrayAnalogMatrix l' (bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ))) := by
  rw [lemma1_subarray_los_norm_sq_eq, lemma1_subarray_los_norm_sq_eq]

/-- Closed-form LoS beamforming power for **Lemma 1** wired directly to eq. (1)'s
`analogBeamformingMatrix` and eq. (8)'s `planarResponseVec` on 1D-indexed sub-arrays
$l \in \mathrm{Fin}(L_1 L_2)$ and local antenna elements $m \in \mathrm{Fin}(M_1 M_2)$. -/
theorem lemma1_eq1_eq8_subarray_norm_sq_eq {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (ck0 : ℂ) (θ0 φ0 θ φ : ℝ)
    (l : Fin (L₁ * L₂)) :
    let hLoS : Fin (L₁ * L₂) × Fin (M₁ * M₂) → ℂ := fun lm =>
      ck0 * planarResponseVec α0 β0 lam δα δβ (L₁ * M₁) (L₂ * M₂) θ0 φ0
        (subarrayToFullGrid L₁ L₂ M₁ M₂
          ((index2DTo1D L₁ L₂).symm lm.1, (index2DTo1D M₁ M₂).symm lm.2))
    let f : Fin (M₁ * M₂) → ℂ :=
      bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ ∘ (index2DTo1D M₁ M₂).symm
    vecNormSq (rowMulAnalogMatrix hLoS (analogBeamformingMatrix (singleSubarrayVec l f))) =
      ‖ck0 * ∑ m : Fin M₁ × Fin M₂,
        planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ0 φ0 m *
          bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m‖ ^ 2 := by
  intro hLoS f
  rw [analogBeamformingMatrix_singleSubarrayVec, vecNormSq_rowMul_singleSubarrayAnalogMatrix]
  have hsum :
      (∑ mIdx : Fin (M₁ * M₂), hLoS (l, mIdx) * f mIdx) =
        ∑ m : Fin M₁ × Fin M₂,
          (ck0 * bsSubarrayPlanarResponseVec α0 β0 lam
              ((M₁ : ℝ) * δα) ((M₂ : ℝ) * δβ) δα δβ θ0 φ0 ((index2DTo1D L₁ L₂).symm l, m)) *
            bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m := by
    rw [← Equiv.sum_comp (index2DTo1D M₁ M₂)]
    apply Finset.sum_congr rfl
    intro m _
    simp only [hLoS, f, Function.comp_apply, Equiv.symm_apply_apply]
    rw [planarResponseVec_subarrayToFullGrid]
  rw [hsum]
  have hfactor :
      (∑ m : Fin M₁ × Fin M₂,
        (ck0 * bsSubarrayPlanarResponseVec α0 β0 lam
            ((M₁ : ℝ) * δα) ((M₂ : ℝ) * δβ) δα δβ θ0 φ0 ((index2DTo1D L₁ L₂).symm l, m)) *
          bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m) =
      cexp (bsSubarrayPhaseOffset α0 β0 lam ((M₁ : ℝ) * δα) ((M₂ : ℝ) * δβ) θ0 φ0
          ((index2DTo1D L₁ L₂).symm l)) *
        (ck0 * ∑ m : Fin M₁ × Fin M₂,
          planarResponseVec α0 β0 lam δα δβ M₁ M₂ θ0 φ0 m *
            bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ m) := by
    simp_rw [bsSubarrayPlanarResponseVec_eq_phase_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hfactor, norm_mul, norm_cexp, one_mul]

/-- **Lemma 1 (Directly wired to eq. 1 `analogBeamformingMatrix` and eq. 8 `planarResponseVec`)**
(`\label{th:2}`, Section IV-C, lines 481–498):
For any two 1D sub-array indices $l, l' \in \mathrm{Fin}(L_1 L_2)$ and any steering angles
$(\theta, \phi)$, activating sub-array $l$ in eq. (1)'s `analogBeamformingMatrix` achieves the
exact same LoS beamforming power against the eq. (5)/eq. (8) full-array LoS channel vector as
activating sub-array $l'$. -/
theorem lemma1_eq1_eq8_subarray_invariant {L₁ L₂ M₁ M₂ : ℕ}
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (ck0 : ℂ) (θ0 φ0 θ φ : ℝ)
    (l l' : Fin (L₁ * L₂)) :
    let hLoS : Fin (L₁ * L₂) × Fin (M₁ * M₂) → ℂ := fun lm =>
      ck0 * planarResponseVec α0 β0 lam δα δβ (L₁ * M₁) (L₂ * M₂) θ0 φ0
        (subarrayToFullGrid L₁ L₂ M₁ M₂
          ((index2DTo1D L₁ L₂).symm lm.1, (index2DTo1D M₁ M₂).symm lm.2))
    let f : Fin (M₁ * M₂) → ℂ :=
      bsAnalogSteeringVec α0 β0 lam δα δβ M₁ M₂ θ φ ∘ (index2DTo1D M₁ M₂).symm
    vecNormSq (rowMulAnalogMatrix hLoS (analogBeamformingMatrix (singleSubarrayVec l f))) =
      vecNormSq (rowMulAnalogMatrix hLoS (analogBeamformingMatrix (singleSubarrayVec l' f))) := by
  dsimp only
  rw [lemma1_eq1_eq8_subarray_norm_sq_eq α0 β0 lam δα δβ ck0 θ0 φ0 θ φ l,
    lemma1_eq1_eq8_subarray_norm_sq_eq α0 β0 lam δα δβ ck0 θ0 φ0 θ φ l']

/-- Algorithm 2, Lines 1–4 (`\label{alg:beamscanning}`, Section IV-C, lines 455–467):
Received direct BS beam-scanning SNR $\mathrm{SNR}_k(i)$ at user $k$ when sub-array $l$ of the
BS transmits codeword $\mathbf{f}^{[\mathrm{BS}]}(i)$. -/
noncomputable def bsBeamScanSNR {L₁ L₂ M₁ M₂ V₁ V₂ : ℕ}
    (P N0 : ℝ)
    (hk0 : (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂) → ℂ)
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (l : Fin L₁ × Fin L₂)
    (i : Fin V₁ × Fin V₂) : ℝ :=
  (P / N0) *
    vecNormSq
      (rowMulAnalogMatrix hk0
        (singleSubarrayAnalogMatrix l (bsCodeword α0 β0 lam δα δβ θGrid φGrid i)))

theorem bsBeamScanSNR_def {L₁ L₂ M₁ M₂ V₁ V₂ : ℕ}
    (P N0 : ℝ)
    (hk0 : (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂) → ℂ)
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (l : Fin L₁ × Fin L₂)
    (i : Fin V₁ × Fin V₂) :
    bsBeamScanSNR P N0 hk0 α0 β0 lam δα δβ θGrid φGrid l i =
      (P / N0) *
        vecNormSq
          (rowMulAnalogMatrix hk0
            (singleSubarrayAnalogMatrix l (bsCodeword α0 β0 lam δα δβ θGrid φGrid i))) := by
  rfl

/-- The reported BS beam-scanning SNR $\mathrm{SNR}_k(i)$ is nonnegative whenever
$P \ge 0$ and $N_0 > 0$. -/
theorem bsBeamScanSNR_nonneg {L₁ L₂ M₁ M₂ V₁ V₂ : ℕ}
    (P N0 : ℝ) (hP : 0 ≤ P) (hN0 : 0 < N0)
    (hk0 : (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂) → ℂ)
    (α0 β0 : Axis) (lam δα δβ : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (l : Fin L₁ × Fin L₂)
    (i : Fin V₁ × Fin V₂) :
    0 ≤ bsBeamScanSNR P N0 hk0 α0 β0 lam δα δβ θGrid φGrid l i := by
  rw [bsBeamScanSNR_def]
  exact mul_nonneg (div_nonneg hP (le_of_lt hN0)) (vecNormSq_nonneg _)

/-- Consequence of Lemma 1 for Algorithm 2 (Section IV-C, lines 459–461):
If the BS--user channel contains only the LoS component, then the reported BS beam-scanning SNR
$\mathrm{SNR}_k(i)$ is identical whichever sub-array $l \in [1:L]$ is activated. -/
theorem bsBeamScanSNR_los_subarray_invariant {L₁ L₂ M₁ M₂ V₁ V₂ : ℕ}
    (P N0 : ℝ) (α0 β0 : Axis) (lam Δα Δβ δα δβ : ℝ)
    (ck0 : ℂ) (θ0 φ0 : ℝ)
    (θGrid : Fin V₁ → ℝ) (φGrid : Fin V₂ → ℝ)
    (l l' : Fin L₁ × Fin L₂) (i : Fin V₁ × Fin V₂) :
    bsBeamScanSNR P N0
      (fun (lm : (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂)) =>
        ck0 * bsSubarrayPlanarResponseVec α0 β0 lam Δα Δβ δα δβ θ0 φ0 lm)
      α0 β0 lam δα δβ θGrid φGrid l i =
    bsBeamScanSNR P N0
      (fun (lm : (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂)) =>
        ck0 * bsSubarrayPlanarResponseVec α0 β0 lam Δα Δβ δα δβ θ0 φ0 lm)
      α0 β0 lam δα δβ θGrid φGrid l' i := by
  rw [bsBeamScanSNR_def, bsBeamScanSNR_def, bsCodeword_def]
  rw [lemma1_subarray_los_norm_sq_invariant α0 β0 lam Δα Δβ δα δβ ck0 θ0 φ0
    (θGrid i.1) (φGrid i.2) l l']

/-- Algorithm 2, Lines 5–11 (`\label{alg:beamscanning}`, Section IV-C, lines 456–475):
Received RIS beam-scanning SNR $\mathrm{SNR}_k^{[\mathrm{RIS}]}(j, i)$ at user $k$ when the
active BS sub-array $l$ steers its beam $\mathbf{f}(\theta_j^{(t,0)}, \phi_j^{(t,0)})$ toward
RIS $j$ and RIS $j$ sets its reflection matrix to codeword $\mathbf{F}_j^{[\mathrm{RIS}]}(i)$. -/
noncomputable def risBeamScanSNR {L₁ L₂ M₁ M₂ N₁ N₂ W₁ W₂ : ℕ}
    (P N0 : ℝ)
    (hkj : Fin N₁ × Fin N₂ → ℂ)
    (Gj : Matrix (Fin N₁ × Fin N₂) ((Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂)) ℂ)
    (α0 β0 αj βj : Axis) (lam δα0 δβ0 δαj δβj : ℝ)
    (θjt0 φjt0 θjr0 φjr0 : ℝ)
    (θRisGrid : Fin W₁ → ℝ) (φRisGrid : Fin W₂ → ℝ)
    (l : Fin L₁ × Fin L₂)
    (i : Fin W₁ × Fin W₂) : ℝ :=
  let fBS := bsAnalogSteeringVec α0 β0 lam δα0 δβ0 M₁ M₂ θjt0 φjt0
  let Sigma := risCodeword αj βj lam δαj δβj θjr0 φjr0 θRisGrid φRisGrid i
  (P / N0) *
    ‖∑ n₁ : Fin N₁ × Fin N₂, ∑ n₂ : Fin N₁ × Fin N₂, ∑ m : Fin M₁ × Fin M₂,
      hkj n₁ * Sigma n₁ n₂ * Gj n₂ (l, m) * fBS m‖ ^ 2

theorem risBeamScanSNR_def {L₁ L₂ M₁ M₂ N₁ N₂ W₁ W₂ : ℕ}
    (P N0 : ℝ)
    (hkj : Fin N₁ × Fin N₂ → ℂ)
    (Gj : Matrix (Fin N₁ × Fin N₂) ((Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂)) ℂ)
    (α0 β0 αj βj : Axis) (lam δα0 δβ0 δαj δβj : ℝ)
    (θjt0 φjt0 θjr0 φjr0 : ℝ)
    (θRisGrid : Fin W₁ → ℝ) (φRisGrid : Fin W₂ → ℝ)
    (l : Fin L₁ × Fin L₂)
    (i : Fin W₁ × Fin W₂) :
    risBeamScanSNR P N0 hkj Gj α0 β0 αj βj lam δα0 δβ0 δαj δβj
        θjt0 φjt0 θjr0 φjr0 θRisGrid φRisGrid l i =
      (P / N0) *
        ‖∑ n₁ : Fin N₁ × Fin N₂, ∑ n₂ : Fin N₁ × Fin N₂, ∑ m : Fin M₁ × Fin M₂,
          hkj n₁ *
            risCodeword αj βj lam δαj δβj θjr0 φjr0 θRisGrid φRisGrid i n₁ n₂ *
            Gj n₂ (l, m) *
            bsAnalogSteeringVec α0 β0 lam δα0 δβ0 M₁ M₂ θjt0 φjt0 m‖ ^ 2 := by
  rfl

/-- The reported RIS beam-scanning SNR $\mathrm{SNR}_k^{[\mathrm{RIS}]}(j, i)$ is nonnegative
whenever $P \ge 0$ and $N_0 > 0$. -/
theorem risBeamScanSNR_nonneg {L₁ L₂ M₁ M₂ N₁ N₂ W₁ W₂ : ℕ}
    (P N0 : ℝ) (hP : 0 ≤ P) (hN0 : 0 < N0)
    (hkj : Fin N₁ × Fin N₂ → ℂ)
    (Gj : Matrix (Fin N₁ × Fin N₂) ((Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂)) ℂ)
    (α0 β0 αj βj : Axis) (lam δα0 δβ0 δαj δβj : ℝ)
    (θjt0 φjt0 θjr0 φjr0 : ℝ)
    (θRisGrid : Fin W₁ → ℝ) (φRisGrid : Fin W₂ → ℝ)
    (l : Fin L₁ × Fin L₂)
    (i : Fin W₁ × Fin W₂) :
    0 ≤ risBeamScanSNR P N0 hkj Gj α0 β0 αj βj lam δα0 δβ0 δαj δβj
      θjt0 φjt0 θjr0 φjr0 θRisGrid φRisGrid l i := by
  rw [risBeamScanSNR_def]
  exact mul_nonneg (div_nonneg hP (le_of_lt hN0)) (sq_nonneg _)

/-- Exact coherent $N^2 = (N_1 N_2)^2$ RIS power gain during Algorithm 2 beam scanning
(Section IV-B & IV-C, eqs. 21–24): for a rank-1 LoS BS--RIS channel
$\mathbf{G}_j(n_2, (l, m)) = c_{G,0}\,a_j(n_2)\,g_{\mathrm{BS}}(l, m)$ and LoS RIS--user channel
$h_{k,j}(n_1) = c_{H,0}\,a_j(n_1)$, when RIS codeword $i$ aligns with the RIS--user LoS angles
$(\theta_{k,j}^{(t,0)}, \phi_{k,j}^{(t,0)})$, the reported RIS beam-scanning SNR equals
$\frac{P}{N_0}(N_1 N_2)^2 |c_{H,0} c_{G,0} \sum_m g_{\mathrm{BS}}(l, m) f_{\mathrm{BS}}(m)|^2$.
-/
theorem risBeamScanSNR_coherent_los {L₁ L₂ M₁ M₂ N₁ N₂ W₁ W₂ : ℕ}
    (P N0 : ℝ)
    (α0 β0 αj βj : Axis) (lam δα0 δβ0 δαj δβj : ℝ)
    (θjt0 φjt0 θjr0 φjr0 θkt0 φkt0 : ℝ)
    (cH0 cG0 : ℂ)
    (gBS : (Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂) → ℂ)
    (θRisGrid : Fin W₁ → ℝ) (φRisGrid : Fin W₂ → ℝ)
    (l : Fin L₁ × Fin L₂)
    (i : Fin W₁ × Fin W₂)
    (hθ : θRisGrid i.1 = θkt0) (hφ : φRisGrid i.2 = φkt0) :
    let hkj : Fin N₁ × Fin N₂ → ℂ := fun n₁ =>
      cH0 * planarResponseVec αj βj lam δαj δβj N₁ N₂ θkt0 φkt0 n₁
    let Gj : Matrix (Fin N₁ × Fin N₂) ((Fin L₁ × Fin L₂) × (Fin M₁ × Fin M₂)) ℂ := fun n₂ lm =>
      cG0 * planarResponseVec αj βj lam δαj δβj N₁ N₂ θjr0 φjr0 n₂ * gBS lm
    let fBS := bsAnalogSteeringVec α0 β0 lam δα0 δβ0 M₁ M₂ θjt0 φjt0
    risBeamScanSNR P N0 hkj Gj α0 β0 αj βj lam δα0 δβ0 δαj δβj
        θjt0 φjt0 θjr0 φjr0 θRisGrid φRisGrid l i =
      (P / N0) * ((N₁ : ℝ) * (N₂ : ℝ)) ^ 2 *
        ‖cH0 * cG0 * ∑ m : Fin M₁ × Fin M₂, gBS (l, m) * fBS m‖ ^ 2 := by
  intro hkj Gj fBS
  rw [risBeamScanSNR_def, risCodeword_def, hθ, hφ]
  have hfactor :
      (∑ n₁ : Fin N₁ × Fin N₂, ∑ n₂ : Fin N₁ × Fin N₂, ∑ m : Fin M₁ × Fin M₂,
        hkj n₁ *
          risSteeredReflectionMatrix αj βj lam δαj δβj θjr0 φjr0 θkt0 φkt0 n₁ n₂ *
          Gj n₂ (l, m) * fBS m) =
        (∑ n₁ : Fin N₁ × Fin N₂, ∑ n₂ : Fin N₁ × Fin N₂,
          planarResponseVec αj βj lam δαj δβj N₁ N₂ θkt0 φkt0 n₁ *
            risSteeredReflectionMatrix αj βj lam δαj δβj θjr0 φjr0 θkt0 φkt0 n₁ n₂ *
            planarResponseVec αj βj lam δαj δβj N₁ N₂ θjr0 φjr0 n₂) *
        (cH0 * cG0 * ∑ m : Fin M₁ × Fin M₂, gBS (l, m) * fBS m) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n₂ _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [hkj, Gj]
    ring
  rw [hfactor, risSteeredReflectionMatrix_coherent_gain, norm_mul, mul_pow,
    Complex.norm_natCast, Nat.cast_mul]
  ring

end Papers.arxiv_2303_11763
