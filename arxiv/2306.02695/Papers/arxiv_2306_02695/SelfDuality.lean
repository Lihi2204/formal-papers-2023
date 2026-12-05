module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, J. M. Isidro,
   Rudranil Roy, "Thermality of the zero-point length and gravitational selfduality",
   arXiv:2306.02695 (v1), https://arxiv.org/abs/2306.02695v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02695.Operators
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Path-Sum Action Self-Duality, Dual Hamiltonian, and Gravitational Self-Duality

This module formalizes the path-sum propagator self-duality from Section 1 and the UV/IR
gravitational self-duality construction from Section 3 of `arXiv:2306.02695v1`, under standard
Lean axioms.

## Main declarations

- `freeActionWeight`, `dualActionWeight`, `dualityDualAction`, `freePropagatorSum`,
  `dualPropagatorSum`: path-sum weights and propagators with duality invariance, UV suppression
  and `S → 0⁺` finiteness, and `L = 0` specialization (`dualActionWeight_invariant`,
  `dualActionWeight_le_freeActionWeight`, `tendsto_dualActionWeight_nhdsGT_zero`,
  `dualPropagatorSum_comp_duality`, `dualPropagatorSum_le_freePropagatorSum`,
  `dualPropagatorSum_zero_length`).
- `dimensionlessHamiltonian`, `dualEnergy`, `dualEnergyLInfty`, `dualHamiltonian`: unbounded
  dimensionless Hamiltonian $H / (\hbar\omega)$, UV/IR spectral reversal
  (`hoEnergy_lt_iff_dualEnergy_gt`), and bounded positive compact self-adjoint inverse $\tilde H$
  (`nonneg_dualHamiltonian`, `isSelfAdjoint_dualHamiltonian`, `isCompactOperator_dualHamiltonian`,
  `dualHamiltonian_dimensionlessHamiltonian`, `dimensionlessHamiltonian_dualHamiltonian`).
- `dualMass`, `dualAreaLevel`, `areaOp`, `bekensteinConstant`, `bhEntropy`, `dualEntropyLevel`,
  `entropyOp`, `dualAreaBoltzmannWeight`, `selfDuality_nonvacuous`: dual Planck-inverted mass
  (`lt_dualMass_of_lt`), positive compact self-adjoint area and entropy operators,
  Bekenstein--Hawking entropy, area Boltzmann law, and joint witness.

## Source correspondence

- `main.tex` (`arXiv:2306.02695v1`):
  - Section 1 (`\ref{1}`, `\ref{sesentaz}`): `freePropagatorSum`, `dualPropagatorSum`,
    `dualActionWeight_invariant`, `dualActionWeight_le_freeActionWeight`,
    `tendsto_dualActionWeight_nhdsGT_zero`, `dualPropagatorSum_comp_duality`,
    `dualPropagatorSum_le_freePropagatorSum`, `dualPropagatorSum_zero_length`.
  - Section 3 (`\ref{fckt}`, `\ref{umkehr}`): `dimensionlessHamiltonian`,
    `harmonicHamiltonian_eq_smul_dimensionlessHamiltonian`, `strictMono_hoEnergy`, `dualEnergy`,
    `hoEnergy_lt_iff_dualEnergy_gt`, `dualHamiltonian`, `dualHamiltonian_apply_eigenstate`,
    `nonneg_dualHamiltonian`, `dualHamiltonian_dimensionlessHamiltonian`,
    `dimensionlessHamiltonian_dualHamiltonian`.
  - Section 3 (`\ref{cuiusregio}`--`\ref{inzz}`): `dualMass`, `mul_dualMass`, `lt_dualMass_of_lt`,
    `areaOp`, `areaOp_apply_eigenstate`, `isSelfAdjoint_areaOp`, `nonneg_areaOp`,
    `isCompactOperator_areaOp`, `bekensteinConstant`, `bhEntropy`, `dualEntropyLevel`, `entropyOp`,
    `entropyOp_apply_eigenstate`, `isSelfAdjoint_entropyOp`, `nonneg_entropyOp`,
    `isCompactOperator_entropyOp`, `dualAreaBoltzmannWeight`,
    `dualAreaBoltzmannWeight_eq_entropy_ratio`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal Topology

namespace Papers.arxiv_2306_02695

/-! ### 1. Path-Sum Propagator and Action Self-Duality -/

/-- Classical free-particle path-sum weight $\exp(-m \mathcal{S})$. -/
def freeActionWeight (m S : ℝ) : ℝ := Real.exp (-m * S)

/-- Definitional unfolding of `freeActionWeight`. -/
theorem freeActionWeight_def (m S : ℝ) : freeActionWeight m S = Real.exp (-m * S) := by rfl

/-- Zero-point-length corrected path-sum weight $\exp(-m(\mathcal{S} + L^2 / \mathcal{S}))$. -/
def dualActionWeight (m L S : ℝ) : ℝ := Real.exp (-m * (S + L ^ 2 / S))

/-- Definitional unfolding of `dualActionWeight`. -/
theorem dualActionWeight_def (m L S : ℝ) :
    dualActionWeight m L S = Real.exp (-m * (S + L ^ 2 / S)) := by rfl

/-- Duality map $\mathcal{S} \mapsto L^2 / \mathcal{S}$ on classical actions. -/
def dualityDualAction (L S : ℝ) : ℝ := L ^ 2 / S

/-- Definitional unfolding of `dualityDualAction`. -/
theorem dualityDualAction_def (L S : ℝ) : dualityDualAction L S = L ^ 2 / S := by rfl

theorem freeActionWeight_pos (m S : ℝ) : 0 < freeActionWeight m S := by
  rw [freeActionWeight_def]; exact Real.exp_pos _

theorem dualActionWeight_pos (m L S : ℝ) : 0 < dualActionWeight m L S := by
  rw [dualActionWeight_def]; exact Real.exp_pos _

/-- The action duality transformation $\mathcal{S} \mapsto L^2 / \mathcal{S}$ is an involution
on nonzero actions when `L ≠ 0`. -/
theorem dualityDualAction_involutive {L S : ℝ} (hL : L ≠ 0) (hS : S ≠ 0) :
    dualityDualAction L (dualityDualAction L S) = S := by
  rw [dualityDualAction_def, dualityDualAction_def]; field_simp [hL, hS]

/-- Invariance of `dualActionWeight` under $\mathcal{S} \leftrightarrow L^2 / \mathcal{S}$. -/
theorem dualActionWeight_invariant (m : ℝ) {L S : ℝ} (hL : L ≠ 0) (hS : S ≠ 0) :
    dualActionWeight m L (dualityDualAction L S) = dualActionWeight m L S := by
  rw [dualActionWeight_def, dualActionWeight_def]
  congr 2; rw [dualityDualAction_def]; field_simp [hL, hS]; ring

/-- Specialization `L = 0` recovers the uncorrected free action weight. -/
theorem dualActionWeight_zero (m S : ℝ) : dualActionWeight m 0 S = freeActionWeight m S := by
  rw [dualActionWeight_def, freeActionWeight_def]; simp

/-- Zero-point-length suppression of the path-sum weight:
$\exp(-m(\mathcal{S} + L^2 / \mathcal{S})) \le \exp(-m\mathcal{S})$ for `0 ≤ m` and `0 < S`. -/
theorem dualActionWeight_le_freeActionWeight {m L S : ℝ} (hm : 0 ≤ m) (hS : 0 < S) :
    dualActionWeight m L S ≤ freeActionWeight m S := by
  rw [dualActionWeight_def, freeActionWeight_def]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (div_nonneg (sq_nonneg L) hS.le))
      (neg_nonpos.mpr hm))

/-- UV finiteness of the zero-point-length path-sum weight: as $\mathcal{S} \to 0^+$,
$\exp(-m(\mathcal{S} + L^2 / \mathcal{S})) \to 0$ whenever `0 < m` and `L ≠ 0`. -/
theorem tendsto_dualActionWeight_nhdsGT_zero {m L : ℝ} (hm : 0 < m) (hL : L ≠ 0) :
    Tendsto (dualActionWeight m L) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun S : ℝ ↦ S) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have h2 : Tendsto (fun S : ℝ ↦ L ^ 2 / S) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_ne_zero hL)
  have h3 : Tendsto (fun S : ℝ ↦ -m * (S + L ^ 2 / S)) (𝓝[>] 0) atBot :=
    (h1.add_atTop h2).const_mul_atTop_of_neg (neg_lt_zero.mpr hm)
  exact (Real.tendsto_exp_atBot.comp h3).congr fun S ↦ (dualActionWeight_def m L S).symm

/-- Path-sum propagator $G_{(L=0)}$ over an arbitrary path index type `ι`. -/
def freePropagatorSum {ι : Type*} (m : ℝ) (S : ι → ℝ) : ℝ := ∑' γ : ι, freeActionWeight m (S γ)

/-- Definitional unfolding of `freePropagatorSum`. -/
theorem freePropagatorSum_def {ι : Type*} (m : ℝ) (S : ι → ℝ) :
    freePropagatorSum m S = ∑' γ : ι, freeActionWeight m (S γ) := by rfl

/-- Zero-point-length corrected path-sum propagator $G_{(L)}$ over path index type `ι`. -/
def dualPropagatorSum {ι : Type*} (m L : ℝ) (S : ι → ℝ) : ℝ :=
  ∑' γ : ι, dualActionWeight m L (S γ)

/-- Definitional unfolding of `dualPropagatorSum`. -/
theorem dualPropagatorSum_def {ι : Type*} (m L : ℝ) (S : ι → ℝ) :
    dualPropagatorSum m L S = ∑' γ : ι, dualActionWeight m L (S γ) := by rfl

/-- Propagator self-duality under replacing `S` by `L^2 / S` across all nonzero-action paths. -/
theorem dualPropagatorSum_comp_duality {ι : Type*} (m : ℝ) {L : ℝ} (hL : L ≠ 0) {S : ι → ℝ}
    (hS : ∀ γ : ι, S γ ≠ 0) :
    dualPropagatorSum m L (fun γ ↦ dualityDualAction L (S γ)) = dualPropagatorSum m L S := by
  rw [dualPropagatorSum_def, dualPropagatorSum_def]
  exact tsum_congr fun γ ↦ dualActionWeight_invariant m hL (hS γ)

/-- Propagator self-duality under a path bijection `σ : ι ≃ ι` satisfying
$\mathcal{S}(\sigma \gamma) = L^2 / \mathcal{S}(\gamma)$. -/
theorem dualPropagatorSum_comp_duality_of_equiv {ι : Type*} (m L : ℝ) {S : ι → ℝ}
    (σ : ι ≃ ι) (hσ : ∀ γ : ι, S (σ γ) = dualityDualAction L (S γ)) :
    dualPropagatorSum m L (fun γ ↦ dualityDualAction L (S γ)) = dualPropagatorSum m L S := by
  rw [dualPropagatorSum_def, dualPropagatorSum_def]
  simp_rw [← hσ]; exact σ.tsum_eq fun γ ↦ dualActionWeight m L (S γ)

/-- Setting `L = 0` reduces `dualPropagatorSum` to `freePropagatorSum`. -/
theorem dualPropagatorSum_zero_length {ι : Type*} (m : ℝ) (S : ι → ℝ) :
    dualPropagatorSum m 0 S = freePropagatorSum m S := by
  rw [dualPropagatorSum_def, freePropagatorSum_def]; simp_rw [dualActionWeight_zero]

/-- UV suppression of the zero-point-length propagator: `G_{(L)} ≤ G_{(L=0)}` for positive
actions and `0 ≤ m`. -/
theorem dualPropagatorSum_le_freePropagatorSum {ι : Type*} {m : ℝ} (L : ℝ) {S : ι → ℝ}
    (hm : 0 ≤ m) (hS : ∀ γ : ι, 0 < S γ)
    (hd : Summable fun γ : ι ↦ dualActionWeight m L (S γ))
    (hf : Summable fun γ : ι ↦ freeActionWeight m (S γ)) :
    dualPropagatorSum m L S ≤ freePropagatorSum m S := by
  rw [dualPropagatorSum_def, freePropagatorSum_def]
  exact hd.tsum_le_tsum (fun γ ↦ dualActionWeight_le_freeActionWeight hm (hS γ)) hf

/-! ### 2. Dimensionless and Dual Hamiltonians -/

/-- Unbounded dimensionless harmonic Hamiltonian $H / (\hbar\omega)$ with eigenvalues `n + 1/2`
on the scaled Hermite eigenbasis `|n⟩`. -/
def dimensionlessHamiltonian (lam0 : ℝ) (hlam : 0 < lam0) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearPMap.unitaryConj (scaledHermiteHilbertBasis lam0 hlam).repr.symm
    (MeasureTheory.lpDiagonalOp fun n : ℕ ↦ (((n : ℝ) + 1 / 2 : ℝ) : ℂ))

/-- Definitional unfolding of `dimensionlessHamiltonian`. -/
theorem dimensionlessHamiltonian_def (lam0 : ℝ) (hlam : 0 < lam0) :
    dimensionlessHamiltonian lam0 hlam =
      LinearPMap.unitaryConj (scaledHermiteHilbertBasis lam0 hlam).repr.symm
        (MeasureTheory.lpDiagonalOp fun n : ℕ ↦ (((n : ℝ) + 1 / 2 : ℝ) : ℂ)) := by rfl

theorem isSelfAdjoint_dimensionlessHamiltonian (lam0 : ℝ) (hlam : 0 < lam0) :
    IsSelfAdjoint (dimensionlessHamiltonian lam0 hlam) :=
  (MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff
    (scaledHermiteHilbertBasis lam0 hlam) _).mpr fun _ ↦ Complex.ofReal_im _

theorem scaledHermiteEigenstate_mem_dimensionlessHamiltonian_domain (lam0 : ℝ) (hlam : 0 < lam0)
    (n : ℕ) :
    scaledHermiteEigenstate lam0 hlam n ∈ (dimensionlessHamiltonian lam0 hlam).domain := by
  rw [dimensionlessHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, scaledHermiteEigenstate_def, HilbertBasis.repr_self]
  exact MeasureTheory.lpDiagonalOp_single_mem _ n 1

private lemma unitaryConj_lpDiagonalOp_repr
    (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (Λ : ℕ → ℂ) (T : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hT : T = LinearPMap.unitaryConj b.repr.symm (MeasureTheory.lpDiagonalOp Λ))
    (x : Lp ℂ 2 (volume : Measure ℝ)) (hx : x ∈ T.domain) (n : ℕ) :
    b.repr (T ⟨x, hx⟩) n = Λ n * b.repr x n := by
  subst hT
  rw [LinearPMap.unitaryConj_apply, b.repr.apply_symm_apply, MeasureTheory.lpDiagonalOp_apply]
  change Λ n * (b.repr.symm.symm x) n = Λ n * b.repr x n
  rw [LinearIsometryEquiv.symm_symm]

/-- Eigenvalue equation for the dimensionless harmonic Hamiltonian on `|n⟩`. -/
@[simp]
theorem dimensionlessHamiltonian_eigenstate (lam0 : ℝ) (hlam : 0 < lam0) (n : ℕ) :
    dimensionlessHamiltonian lam0 hlam
      ⟨scaledHermiteEigenstate lam0 hlam n,
        scaledHermiteEigenstate_mem_dimensionlessHamiltonian_domain lam0 hlam n⟩ =
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) • scaledHermiteEigenstate lam0 hlam n := by
  apply (scaledHermiteHilbertBasis lam0 hlam).repr.injective
  apply lp.ext; ext k
  rw [unitaryConj_lpDiagonalOp_repr _ _ _ (dimensionlessHamiltonian_def lam0 hlam) _ _ k,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, scaledHermiteEigenstate_def,
    HilbertBasis.repr_self, lp.single_apply]
  by_cases hk : k = n <;> simp [hk]

/-- When `hbar * omega ≠ 0`, `harmonicHamiltonian` and `(hbar * omega : ℂ) •
dimensionlessHamiltonian` share the same domain and agree pointwise on it. -/
theorem harmonicHamiltonian_eq_smul_dimensionlessHamiltonian
    (lam0 hbar omega : ℝ) (hlam : 0 < lam0) (hho : hbar * omega ≠ 0) :
    harmonicHamiltonian lam0 hbar omega hlam =
      ((hbar * omega : ℝ) : ℂ) • dimensionlessHamiltonian lam0 hlam := by
  have hdom : (harmonicHamiltonian lam0 hbar omega hlam).domain =
      (((hbar * omega : ℝ) : ℂ) • dimensionlessHamiltonian lam0 hlam).domain := by
    ext f
    rw [harmonicHamiltonian_def, LinearPMap.smul_domain, dimensionlessHamiltonian_def,
      LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    have hnorm : (fun n : ℕ ↦ ‖((hoEnergy hbar omega n : ℝ) : ℂ)‖ ^ 2 *
          ‖(scaledHermiteHilbertBasis lam0 hlam).repr f n‖ ^ 2) =
        fun n : ℕ ↦ ‖((hbar * omega : ℝ) : ℂ)‖ ^ 2 * (‖(((n : ℝ) + 1 / 2 : ℝ) : ℂ)‖ ^ 2 *
          ‖(scaledHermiteHilbertBasis lam0 hlam).repr f n‖ ^ 2) := by
      ext n
      rw [hoEnergy_def, show (((((n : ℝ) + 1 / 2) * hbar * omega : ℝ) : ℂ)) =
        ((hbar * omega : ℝ) : ℂ) * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_mul, mul_pow]; ring
    rw [hnorm]; exact summable_mul_left_iff (by simpa using hho)
  refine LinearPMap.ext hdom fun f hf1 _ ↦ ?_
  rw [LinearPMap.smul_apply]
  apply (scaledHermiteHilbertBasis lam0 hlam).repr.injective
  apply lp.ext; ext n
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    unitaryConj_lpDiagonalOp_repr _ _ _ (harmonicHamiltonian_def lam0 hbar omega hlam) f hf1 n,
    unitaryConj_lpDiagonalOp_repr _ _ _ (dimensionlessHamiltonian_def lam0 hlam) f _ n,
    hoEnergy_def]
  push_cast; ring

/-- Strict monotonicity of the harmonic oscillator energy spectrum
$\varepsilon_n = (n + 1/2)\hbar\omega$ for `0 < hbar * omega`. -/
theorem strictMono_hoEnergy {hbar omega : ℝ} (hho : 0 < hbar * omega) :
    StrictMono (hoEnergy hbar omega) := fun _ _ hmn ↦ by
  rw [hoEnergy_def, hoEnergy_def, mul_assoc ((_ : ℝ) + 1 / 2), mul_assoc ((_ : ℝ) + 1 / 2)]
  exact mul_lt_mul_of_pos_right (by gcongr) hho

/-- Dual dimensionless energy eigenvalues $\tilde E_n = (n + 1/2)^{-1}$. -/
def dualEnergy (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2)⁻¹

/-- Definitional unfolding of `dualEnergy`. -/
theorem dualEnergy_def (n : ℕ) : dualEnergy n = ((n : ℝ) + 1 / 2)⁻¹ := by rfl

theorem dualEnergy_pos (n : ℕ) : 0 < dualEnergy n := by rw [dualEnergy_def]; positivity

theorem dualEnergy_le_two (n : ℕ) : dualEnergy n ≤ 2 := by
  rw [dualEnergy_def]
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq (by norm_num)

/-- UV/IR monotonicity: `dualEnergy` is strictly decreasing in `n`. -/
theorem strictAnti_dualEnergy : StrictAnti dualEnergy := fun m n hmn ↦ by
  rw [dualEnergy_def, dualEnergy_def]; exact inv_strictAnti₀ (by positivity) (by gcongr)

theorem antitone_dualEnergy : Antitone dualEnergy := strictAnti_dualEnergy.antitone

/-- UV/IR spectral reversal between the harmonic oscillator energy levels $\varepsilon_n$ and the
dual dimensionless eigenvalues $\tilde E_n = (n + 1/2)^{-1}$. -/
theorem hoEnergy_lt_iff_dualEnergy_gt {hbar omega : ℝ} (hho : 0 < hbar * omega) (m n : ℕ) :
    hoEnergy hbar omega m < hoEnergy hbar omega n ↔ dualEnergy n < dualEnergy m :=
  (strictMono_hoEnergy hho).lt_iff_lt.trans strictAnti_dualEnergy.lt_iff_gt.symm

theorem tendsto_dualEnergy_atTop : Tendsto dualEnergy atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_inv_atTop_zero.comp h).congr fun n ↦ (dualEnergy_def n).symm

/-- Bounded sequence of dual eigenvalues $(\tilde E_n)_{n \in \mathbb{N}}$ in `ℓ^∞(ℕ, ℂ)`. -/
def dualEnergyLInfty : ℓ^∞(ℕ, ℂ) :=
  lp.ofAntitone ℂ (c := fun n ↦ ⟨dualEnergy n, (dualEnergy_pos n).le⟩)
    fun _ _ hmn ↦ antitone_dualEnergy hmn

/-- Definitional unfolding of `dualEnergyLInfty`. -/
theorem dualEnergyLInfty_def :
    dualEnergyLInfty =
      lp.ofAntitone ℂ (c := fun n ↦ ⟨dualEnergy n, (dualEnergy_pos n).le⟩)
        fun _ _ hmn ↦ antitone_dualEnergy hmn := by rfl

@[simp]
theorem dualEnergyLInfty_apply (n : ℕ) : dualEnergyLInfty n = ((dualEnergy n : ℝ) : ℂ) :=
  lp.ofAntitone_apply ℂ (c := fun k ↦ ⟨dualEnergy k, (dualEnergy_pos k).le⟩)
    (fun _ _ hmn ↦ antitone_dualEnergy hmn) n

theorem norm_dualEnergyLInfty : ‖dualEnergyLInfty‖ = 2 := by
  refine le_antisymm (lp.norm_le_of_forall_le (by norm_num) fun n ↦ ?_) ?_
  · rw [dualEnergyLInfty_apply, Complex.norm_real, Real.norm_of_nonneg (dualEnergy_pos n).le]
    exact dualEnergy_le_two n
  · have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero dualEnergyLInfty 0
    rw [dualEnergyLInfty_apply, Complex.norm_real,
      Real.norm_of_nonneg (dualEnergy_pos 0).le, dualEnergy_def] at h0
    norm_num at h0; exact h0

/-- Bounded dual Hamiltonian $\tilde H = (H / (\hbar\omega))^{-1}$ on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def dualHamiltonian (lam0 : ℝ) (hlam : 0 < lam0) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  let e := (scaledHermiteHilbertBasis lam0 hlam).repr.toContinuousLinearEquiv.symm
  e.conjContinuousAlgEquiv (lp.diagonalCLM (p := 2) dualEnergyLInfty)

/-- Definitional unfolding of `dualHamiltonian`. -/
theorem dualHamiltonian_def (lam0 : ℝ) (hlam : 0 < lam0) :
    dualHamiltonian lam0 hlam =
      let e := (scaledHermiteHilbertBasis lam0 hlam).repr.toContinuousLinearEquiv.symm
      e.conjContinuousAlgEquiv (lp.diagonalCLM (p := 2) dualEnergyLInfty) := by rfl

theorem dualHamiltonian_apply (lam0 : ℝ) (hlam : 0 < lam0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dualHamiltonian lam0 hlam f =
      (scaledHermiteHilbertBasis lam0 hlam).repr.symm
        (lp.diagonalCLM (p := 2) dualEnergyLInfty
          ((scaledHermiteHilbertBasis lam0 hlam).repr f)) := by
  rw [dualHamiltonian_def, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]; rfl

/-- Dual Hamiltonian eigenvalue equation $\tilde H |n\rangle = \tilde E_n |n\rangle$. -/
@[simp]
theorem dualHamiltonian_apply_eigenstate (lam0 : ℝ) (hlam : 0 < lam0) (n : ℕ) :
    dualHamiltonian lam0 hlam (scaledHermiteEigenstate lam0 hlam n) =
      ((dualEnergy n : ℝ) : ℂ) • scaledHermiteEigenstate lam0 hlam n := by
  rw [dualHamiltonian_apply, scaledHermiteEigenstate_def, HilbertBasis.repr_self,
    lp.diagonalCLM_single, dualEnergyLInfty_apply, ← smul_eq_mul, lp.single_smul,
    map_smul, HilbertBasis.repr_symm_single]

theorem norm_dualHamiltonian (lam0 : ℝ) (hlam : 0 < lam0) :
    ‖dualHamiltonian lam0 hlam‖ = 2 := by
  let b := scaledHermiteHilbertBasis lam0 hlam
  have heq : dualHamiltonian lam0 hlam = (b.repr.symm : ℓ^2(ℕ, ℂ) →L[ℂ] _).comp
      ((lp.diagonalCLM (p := 2) dualEnergyLInfty).comp (b.repr : _ →L[ℂ] ℓ^2(ℕ, ℂ))) := by
    ext f; rw [dualHamiltonian_apply]; rfl
  rw [heq, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, lp.norm_diagonalCLM,
    norm_dualEnergyLInfty]

private lemma dualHamiltonian_repr_apply (lam0 : ℝ) (hlam : 0 < lam0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    (scaledHermiteHilbertBasis lam0 hlam).repr (dualHamiltonian lam0 hlam f) n =
      ((dualEnergy n : ℝ) : ℂ) * (scaledHermiteHilbertBasis lam0 hlam).repr f n := by
  rw [dualHamiltonian_apply, (scaledHermiteHilbertBasis lam0 hlam).repr.apply_symm_apply,
    lp.diagonalCLM_apply, dualEnergyLInfty_apply]

/-- Self-adjointness of `dualHamiltonian` in inner-product form. -/
theorem inner_dualHamiltonian_selfAdjoint (lam0 : ℝ) (hlam : 0 < lam0)
    (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪f, dualHamiltonian lam0 hlam g⟫_ℂ = ⟪dualHamiltonian lam0 hlam f, g⟫_ℂ := by
  let r := (scaledHermiteHilbertBasis lam0 hlam).repr
  rw [← r.inner_map_map f _, ← r.inner_map_map _ g, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [r, dualHamiltonian_repr_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

theorem isSelfAdjoint_dualHamiltonian (lam0 : ℝ) (hlam : 0 < lam0) :
    IsSelfAdjoint (dualHamiltonian lam0 hlam) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦
    (inner_dualHamiltonian_selfAdjoint lam0 hlam f g).symm

/-- Loewner nonnegativity `0 ≤ dualHamiltonian lam0 hlam` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem nonneg_dualHamiltonian (lam0 : ℝ) (hlam : 0 < lam0) :
    0 ≤ dualHamiltonian lam0 hlam := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let r := (scaledHermiteHilbertBasis lam0 hlam).repr
  have hinner : ⟪dualHamiltonian lam0 hlam x, x⟫_ℂ =
      ((∑' n : ℕ, dualEnergy n * ‖r x n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← r.inner_map_map _ x, lp.inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [r]
    rw [dualHamiltonian_repr_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_left_comm,
      Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, tsum_nonneg fun n ↦ mul_nonneg (dualEnergy_pos n).le (sq_nonneg _)⟩

private lemma nonneg_ofReal_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℝ} (hr : 0 ≤ r) {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    0 ≤ ((r : ℝ) : ℂ) • T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex] at hT ⊢
  intro x
  obtain ⟨him, hre⟩ := hT x
  simp only [FunLike.coe_smul, Pi.smul_apply, inner_smul_left, Complex.conj_ofReal,
    RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact ⟨by rw [Complex.ofReal_mul, ← RCLike.re_to_complex, him], mul_nonneg hr hre⟩

/-- Compactness of `dualHamiltonian` via vanishing dual eigenvalues at infinity. -/
theorem isCompactOperator_dualHamiltonian (lam0 : ℝ) (hlam : 0 < lam0) :
    IsCompactOperator (dualHamiltonian lam0 hlam) := by
  have htend : Tendsto (fun n : ℕ ↦ ‖dualEnergyLInfty n‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    refine tendsto_dualEnergy_atTop.congr fun n ↦ ?_
    rw [dualEnergyLInfty_apply, Complex.norm_real, Real.norm_of_nonneg (dualEnergy_pos n).le]
  let R : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
    (scaledHermiteHilbertBasis lam0 hlam).repr
  let L : ℓ^2(ℕ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (scaledHermiteHilbertBasis lam0 hlam).repr.symm
  rw [show (dualHamiltonian lam0 hlam : _ → _) =
      (L : _ → _) ∘ ((lp.diagonalCLM (p := 2) dualEnergyLInfty : _ → _) ∘ (R : _ → _)) from
    funext (dualHamiltonian_apply lam0 hlam)]
  exact ((lp.isCompactOperator_diagonalCLM dualEnergyLInfty htend).comp_clm R).clm_comp L

/-- Left inverse identity $\tilde H (H / (\hbar\omega)) f = f$ on the domain of
`dimensionlessHamiltonian`. -/
theorem dualHamiltonian_dimensionlessHamiltonian (lam0 : ℝ) (hlam : 0 < lam0)
    (f : (dimensionlessHamiltonian lam0 hlam).domain) :
    dualHamiltonian lam0 hlam (dimensionlessHamiltonian lam0 hlam f) =
      (f : Lp ℂ 2 (volume : Measure ℝ)) := by
  rcases f with ⟨x, hx⟩
  apply (scaledHermiteHilbertBasis lam0 hlam).repr.injective; apply lp.ext; ext n
  rw [dualHamiltonian_repr_apply,
    unitaryConj_lpDiagonalOp_repr _ _ _ (dimensionlessHamiltonian_def lam0 hlam) x hx n,
    dualEnergy_def, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]

/-- The image of `dualHamiltonian` always lies in the domain of `dimensionlessHamiltonian`. -/
theorem dualHamiltonian_mem_dimensionlessHamiltonian_domain (lam0 : ℝ) (hlam : 0 < lam0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dualHamiltonian lam0 hlam f ∈ (dimensionlessHamiltonian lam0 hlam).domain := by
  rw [dimensionlessHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff,
    show (fun n : ℕ ↦ (((n : ℝ) + 1 / 2 : ℝ) : ℂ) *
        (scaledHermiteHilbertBasis lam0 hlam).repr (dualHamiltonian lam0 hlam f) n) =
      ((scaledHermiteHilbertBasis lam0 hlam).repr f : ℕ → ℂ) by
    ext n; rw [dualHamiltonian_repr_apply, dualEnergy_def, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]]
  exact ((scaledHermiteHilbertBasis lam0 hlam).repr f).2

/-- Right inverse identity $(H / (\hbar\omega)) \tilde H f = f$ on all of `Lp ℂ 2 volume`. -/
theorem dimensionlessHamiltonian_dualHamiltonian (lam0 : ℝ) (hlam : 0 < lam0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dimensionlessHamiltonian lam0 hlam
      ⟨dualHamiltonian lam0 hlam f,
        dualHamiltonian_mem_dimensionlessHamiltonian_domain lam0 hlam f⟩ = f := by
  apply (scaledHermiteHilbertBasis lam0 hlam).repr.injective; apply lp.ext; ext n
  rw [unitaryConj_lpDiagonalOp_repr _ _ _ (dimensionlessHamiltonian_def lam0 hlam) _ _ n,
    dualHamiltonian_repr_apply, dualEnergy_def, Complex.ofReal_inv]
  have hne : (((n : ℝ) + 1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-! ### 3. Dual Mass, Area Operator, Bekenstein--Hawking Entropy, and Entropic Boltzmann Law -/

/-- Dual mass $\tilde m = M_P^2 / m$ relative to the Planck mass $M_P$. -/
def dualMass (M_P m : ℝ) : ℝ := M_P ^ 2 / m

/-- Definitional unfolding of `dualMass`. -/
theorem dualMass_def (M_P m : ℝ) : dualMass M_P m = M_P ^ 2 / m := by rfl

theorem mul_dualMass (M_P : ℝ) {m : ℝ} (hm : m ≠ 0) : m * dualMass M_P m = M_P ^ 2 := by
  rw [dualMass_def]; exact mul_div_cancel₀ _ hm

theorem dualMass_dualMass {M_P m : ℝ} (hMP : M_P ≠ 0) (hm : m ≠ 0) :
    dualMass M_P (dualMass M_P m) = m := by
  rw [dualMass_def, dualMass_def]; field_simp [hMP, hm]

theorem strictAntiOn_dualMass {M_P : ℝ} (hMP : 0 < M_P) :
    StrictAntiOn (dualMass M_P) (Ioi 0) := fun _ ha _ hb hab ↦ by
  rw [dualMass_def, dualMass_def]; exact div_lt_div_of_pos_left (pow_pos hMP 2) ha hab

/-- Sub-Planckian mass `0 < m < M_P` maps to super-Planckian dual mass `M_P < dualMass M_P m`. -/
theorem lt_dualMass_of_lt {M_P m : ℝ} (hMP : 0 < M_P) (hm : 0 < m) (hlt : m < M_P) :
    M_P < dualMass M_P m := by
  rw [dualMass_def, lt_div_iff₀ hm]
  nlinarith

/-- Quantized area level $\tilde A_n = L^2 / (n + 1/2)$ of the dual system. -/
def dualAreaLevel (L : ℝ) (n : ℕ) : ℝ := L ^ 2 / ((n : ℝ) + 1 / 2)

/-- Definitional unfolding of `dualAreaLevel`. -/
theorem dualAreaLevel_def (L : ℝ) (n : ℕ) : dualAreaLevel L n = L ^ 2 / ((n : ℝ) + 1 / 2) := by rfl

theorem dualAreaLevel_eq (L : ℝ) (n : ℕ) : dualAreaLevel L n = L ^ 2 * dualEnergy n := by
  rw [dualAreaLevel_def, dualEnergy_def, div_eq_mul_inv]

theorem strictAnti_dualAreaLevel {L : ℝ} (hL : L ≠ 0) : StrictAnti (dualAreaLevel L) := by
  intro m n hmn; rw [dualAreaLevel_eq, dualAreaLevel_eq]
  exact mul_lt_mul_of_pos_left (strictAnti_dualEnergy hmn) (sq_pos_of_ne_zero hL)

/-- Bounded area operator $\tilde A = L^2 \tilde H$ on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def areaOp (lam0 L : ℝ) (hlam : 0 < lam0) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((L ^ 2 : ℝ) : ℂ) • dualHamiltonian lam0 hlam

/-- Definitional unfolding of `areaOp`. -/
theorem areaOp_def (lam0 L : ℝ) (hlam : 0 < lam0) :
    areaOp lam0 L hlam = ((L ^ 2 : ℝ) : ℂ) • dualHamiltonian lam0 hlam := by rfl

/-- Area operator eigenvalue equation $\tilde A |n\rangle = \tilde A_n |n\rangle$. -/
@[simp]
theorem areaOp_apply_eigenstate (lam0 L : ℝ) (hlam : 0 < lam0) (n : ℕ) :
    areaOp lam0 L hlam (scaledHermiteEigenstate lam0 hlam n) =
      ((dualAreaLevel L n : ℝ) : ℂ) • scaledHermiteEigenstate lam0 hlam n := by
  rw [areaOp_def, FunLike.coe_smul, Pi.smul_apply, dualHamiltonian_apply_eigenstate,
    smul_smul, ← Complex.ofReal_mul, ← dualAreaLevel_eq]

/-- Self-adjointness of the bounded area operator `areaOp`. -/
theorem isSelfAdjoint_areaOp (lam0 L : ℝ) (hlam : 0 < lam0) :
    IsSelfAdjoint (areaOp lam0 L hlam) := by
  rw [areaOp_def]
  exact (isSelfAdjoint_iff.mpr (Complex.conj_ofReal (L ^ 2))).smul
    (isSelfAdjoint_dualHamiltonian lam0 hlam)

/-- Loewner nonnegativity `0 ≤ areaOp lam0 L hlam` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem nonneg_areaOp (lam0 L : ℝ) (hlam : 0 < lam0) :
    0 ≤ areaOp lam0 L hlam := by
  rw [areaOp_def]
  exact nonneg_ofReal_smul (sq_nonneg L) (nonneg_dualHamiltonian lam0 hlam)

/-- Compactness of the bounded area operator `areaOp`. -/
theorem isCompactOperator_areaOp (lam0 L : ℝ) (hlam : 0 < lam0) :
    IsCompactOperator (areaOp lam0 L hlam) := by
  rw [areaOp_def]
  exact (isCompactOperator_dualHamiltonian lam0 hlam).smul ((L ^ 2 : ℝ) : ℂ)

/-- Bekenstein--Hawking proportionality constant $k = k_B c^3 / (4 \hbar G)$. -/
def bekensteinConstant (kB c hbar G : ℝ) : ℝ := kB * c ^ 3 / (4 * hbar * G)

/-- Definitional unfolding of `bekensteinConstant`. -/
theorem bekensteinConstant_def (kB c hbar G : ℝ) :
    bekensteinConstant kB c hbar G = kB * c ^ 3 / (4 * hbar * G) := by rfl

theorem bekensteinConstant_pos {kB c hbar G : ℝ}
    (hkB : 0 < kB) (hc : 0 < c) (hhbar : 0 < hbar) (hG : 0 < G) :
    0 < bekensteinConstant kB c hbar G := by rw [bekensteinConstant_def]; positivity

/-- Bekenstein--Hawking black-hole entropy $S_{BH} = k A_{BH}$. -/
def bhEntropy (kB c hbar G A_BH : ℝ) : ℝ := bekensteinConstant kB c hbar G * A_BH

/-- Definitional unfolding of `bhEntropy`. -/
theorem bhEntropy_def (kB c hbar G A_BH : ℝ) :
    bhEntropy kB c hbar G A_BH = bekensteinConstant kB c hbar G * A_BH := by rfl

/-- Dual entropy eigenvalue $\tilde S_n = k \tilde A_n$. -/
def dualEntropyLevel (kB c hbar G L : ℝ) (n : ℕ) : ℝ :=
  bekensteinConstant kB c hbar G * dualAreaLevel L n

/-- Definitional unfolding of `dualEntropyLevel`. -/
theorem dualEntropyLevel_def (kB c hbar G L : ℝ) (n : ℕ) :
    dualEntropyLevel kB c hbar G L n = bekensteinConstant kB c hbar G * dualAreaLevel L n := by rfl

/-- Bounded entropy operator $\tilde S = k \tilde A$ on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def entropyOp (lam0 kB c hbar G L : ℝ) (hlam : 0 < lam0) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((bekensteinConstant kB c hbar G : ℝ) : ℂ) • areaOp lam0 L hlam

/-- Definitional unfolding of `entropyOp`. -/
theorem entropyOp_def (lam0 kB c hbar G L : ℝ) (hlam : 0 < lam0) :
    entropyOp lam0 kB c hbar G L hlam =
      ((bekensteinConstant kB c hbar G : ℝ) : ℂ) • areaOp lam0 L hlam := by rfl

/-- Entropy operator eigenvalue equation $\tilde S |n\rangle = \tilde S_n |n\rangle$. -/
@[simp]
theorem entropyOp_apply_eigenstate (lam0 kB c hbar G L : ℝ) (hlam : 0 < lam0) (n : ℕ) :
    entropyOp lam0 kB c hbar G L hlam (scaledHermiteEigenstate lam0 hlam n) =
      ((dualEntropyLevel kB c hbar G L n : ℝ) : ℂ) • scaledHermiteEigenstate lam0 hlam n := by
  rw [entropyOp_def, FunLike.coe_smul, Pi.smul_apply, areaOp_apply_eigenstate,
    smul_smul, ← Complex.ofReal_mul, ← dualEntropyLevel_def]

theorem entropyOp_eq_smul_dualHamiltonian (lam0 kB c hbar G L : ℝ) (hlam : 0 < lam0) :
    entropyOp lam0 kB c hbar G L hlam =
      ((bekensteinConstant kB c hbar G * L ^ 2 : ℝ) : ℂ) • dualHamiltonian lam0 hlam := by
  rw [entropyOp_def, areaOp_def, smul_smul, ← Complex.ofReal_mul]

/-- Self-adjointness of the bounded entropy operator `entropyOp`. -/
theorem isSelfAdjoint_entropyOp (lam0 kB c hbar G L : ℝ) (hlam : 0 < lam0) :
    IsSelfAdjoint (entropyOp lam0 kB c hbar G L hlam) := by
  rw [entropyOp_def]
  exact (isSelfAdjoint_iff.mpr (Complex.conj_ofReal (bekensteinConstant kB c hbar G))).smul
    (isSelfAdjoint_areaOp lam0 L hlam)

/-- Loewner nonnegativity `0 ≤ entropyOp lam0 kB c hbar G L hlam` when the Bekenstein--Hawking
proportionality constant is nonnegative. -/
theorem nonneg_entropyOp (lam0 kB c hbar G L : ℝ) (hlam : 0 < lam0)
    (hk : 0 ≤ bekensteinConstant kB c hbar G) :
    0 ≤ entropyOp lam0 kB c hbar G L hlam := by
  rw [entropyOp_def]
  exact nonneg_ofReal_smul hk (nonneg_areaOp lam0 L hlam)

/-- Compactness of the bounded entropy operator `entropyOp`. -/
theorem isCompactOperator_entropyOp (lam0 kB c hbar G L : ℝ) (hlam : 0 < lam0) :
    IsCompactOperator (entropyOp lam0 kB c hbar G L hlam) := by
  rw [entropyOp_def]
  exact (isCompactOperator_areaOp lam0 L hlam).smul ((bekensteinConstant kB c hbar G : ℝ) : ℂ)

/-- Area Boltzmann weight $\exp(-\tilde A_n / A_{BH})$ in the entropy reservoir. -/
def dualAreaBoltzmannWeight (L A_BH : ℝ) (n : ℕ) : ℝ := Real.exp (-dualAreaLevel L n / A_BH)

/-- Definitional unfolding of `dualAreaBoltzmannWeight`. -/
theorem dualAreaBoltzmannWeight_def (L A_BH : ℝ) (n : ℕ) :
    dualAreaBoltzmannWeight L A_BH n = Real.exp (-dualAreaLevel L n / A_BH) := by rfl

theorem dualAreaBoltzmannWeight_eq_entropy_ratio {kB c hbar G : ℝ} (L A_BH : ℝ) (n : ℕ)
    (hkB : 0 < kB) (hc : 0 < c) (hhbar : 0 < hbar) (hG : 0 < G) (hA : A_BH ≠ 0) :
    dualAreaBoltzmannWeight L A_BH n =
      Real.exp (-dualEntropyLevel kB c hbar G L n / bhEntropy kB c hbar G A_BH) := by
  rw [dualAreaBoltzmannWeight_def, dualEntropyLevel_def, bhEntropy_def]
  congr 1; field_simp [(bekensteinConstant_pos hkB hc hhbar hG).ne', hA]

theorem dualAreaBoltzmannWeight_lt_one {L A_BH : ℝ} (hL : L ≠ 0) (hA : 0 < A_BH) (n : ℕ) :
    dualAreaBoltzmannWeight L A_BH n < 1 := by
  rw [dualAreaBoltzmannWeight_def, Real.exp_lt_one_iff, dualAreaLevel_eq]
  exact div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hL) (dualEnergy_pos n))) hA

theorem strictMono_dualAreaBoltzmannWeight {L A_BH : ℝ} (hL : L ≠ 0) (hA : 0 < A_BH) :
    StrictMono (dualAreaBoltzmannWeight L A_BH) := fun _ _ hmn ↦ by
  rw [dualAreaBoltzmannWeight_def, dualAreaBoltzmannWeight_def]
  exact Real.exp_strictMono (div_lt_div_of_pos_right (neg_lt_neg (strictAnti_dualAreaLevel hL hmn))
    hA)

theorem tendsto_dualAreaBoltzmannWeight_atTop (L A_BH : ℝ) :
    Tendsto (dualAreaBoltzmannWeight L A_BH) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ -(L ^ 2 * dualEnergy n) / A_BH) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul tendsto_dualEnergy_atTop).neg).div_const A_BH
  have hexp2 := Real.continuous_exp.continuousAt.tendsto.comp hexp
  rw [Real.exp_zero] at hexp2
  exact hexp2.congr fun n ↦ by rw [dualAreaBoltzmannWeight_def, dualAreaLevel_eq]; rfl

/-- Joint non-vacuity witness for scale, dual mass, area/entropy levels, and `entropyOp`. -/
theorem selfDuality_nonvacuous :
    ∃ (hbar m omega M_P L kB c G A_BH : ℝ) (hlam : 0 < oscillatorLengthScale hbar m omega),
      0 < hbar ∧ 0 < m ∧ 0 < omega ∧ hbar * omega ≠ 0 ∧ 0 < M_P ∧ L ≠ 0 ∧
        0 < kB ∧ 0 < c ∧ 0 < G ∧ 0 < A_BH ∧
        oscillatorLengthScale hbar m omega = 1 ∧ dualMass M_P m = 4 ∧ dualAreaLevel L 0 = 8 ∧
        bekensteinConstant kB c hbar G = 1 / 4 ∧ dualAreaBoltzmannWeight L A_BH 0 < 1 ∧
        entropyOp (oscillatorLengthScale hbar m omega) kB c hbar G L hlam
          (scaledHermiteEigenstate (oscillatorLengthScale hbar m omega) hlam 0) =
          (2 : ℂ) • scaledHermiteEigenstate (oscillatorLengthScale hbar m omega) hlam 0 := by
  have hlam : 0 < oscillatorLengthScale 1 1 1 := oscillatorLengthScale_pos one_pos one_pos one_pos
  refine ⟨1, 1, 1, 2, 2, 1, 1, 1, 1, hlam, one_pos, one_pos, one_pos, by norm_num, by norm_num,
    by norm_num, one_pos, one_pos, one_pos, one_pos, ?_, ?_, ?_, ?_,
    dualAreaBoltzmannWeight_lt_one (by norm_num) one_pos 0, ?_⟩
  · rw [oscillatorLengthScale_def]; norm_num
  · rw [dualMass_def]; norm_num
  · rw [dualAreaLevel_def]; norm_num
  · rw [bekensteinConstant_def]; norm_num
  · rw [entropyOp_apply_eigenstate, dualEntropyLevel_def, bekensteinConstant_def,
      dualAreaLevel_def]; norm_num

end Papers.arxiv_2306_02695

end
