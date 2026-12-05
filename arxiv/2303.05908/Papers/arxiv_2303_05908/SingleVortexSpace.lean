module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v1),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Single-Vortex Hilbert Space and Internal Oscillator Ladder Operators

Formalization of the single-vortex Hilbert space, harmonic-oscillator
Fock basis states, ladder operators, canonical commutation relation, and mode Hilbert-sum
decomposition from Section 3 of S. V. Talalov, *The turbulence development at its initial stage:
a scenario based on the idea of vortices decay* (`arXiv:2303.05908v1`,
https://arxiv.org/abs/2303.05908), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_05908.MomentumHilbert`: momentum-space Hilbert space
  $L^2(\mathbb{R}^3; \mathbb{C})$ of a single structureless $3\mathrm{D}$ vortex.
* `Papers.arxiv_2303_05908.OscillatorHilbert`, `Papers.arxiv_2303_05908.oscKet`,
  `Papers.arxiv_2303_05908.oscillatorFockEquiv`: internal harmonic oscillator Hilbert space
  $\boldsymbol{H}_b = \ell^2(\mathbb{N}; \mathbb{C})$, Fock basis kets $|n\rangle$, and unitary
  identification with $\mathcal{F}_s(\mathbb{C})$.
* `Papers.arxiv_2303_05908.oscNumberOp`, `Papers.arxiv_2303_05908.oscAnnihilOp`,
  `Papers.arxiv_2303_05908.oscCreateOp`, `Papers.arxiv_2303_05908.iterOscCreateKet`,
  `Papers.arxiv_2303_05908.oscAnnihilOp_zero`,
  `Papers.arxiv_2303_05908.oscKet_eq_iter_oscCreateOp`,
  `Papers.arxiv_2303_05908.oscCommutator_eq_id`: internal ladder operators $\hat{b}, \hat{b}^+$,
  Fock-state generation $|n\rangle = (n!)^{-1/2} (\hat{b}^+)^n |0_b\rangle$, and canonical
  commutation relation $[\hat{b}, \hat{b}^+] = \hat{I}_b$ on $\mathcal{D}(\hat{N}_b)$.
* `Papers.arxiv_2303_05908.SingleVortexHilbert`, `Papers.arxiv_2303_05908.singleVortexKet`,
  `Papers.arxiv_2303_05908.singleVortexEquivLp`, `Papers.arxiv_2303_05908.singleVortexMode`,
  `Papers.arxiv_2303_05908.norm_sq_singleVortex_eq_tsum`: completed single-vortex Hilbert space
  $\boldsymbol{H}_1 = \boldsymbol{H}_{pq} \widehat{\otimes} \boldsymbol{H}_b$ and its
  $\ell^2(\mathbb{N}; L^2(\mathbb{R}^3))$ mode decomposition.

## Source correspondence

Corresponds to `Talalov_2023_revised2.tex` (`arXiv:2303.05908v1`),
Section 3 (`\label{space_quant}` and internal harmonic oscillator basis and ladder formulas).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal TensorProduct Topology

namespace Papers.arxiv_2303_05908

/-- Momentum-space Hilbert space $\boldsymbol{H}_{pq} = L^2(\mathbb{R}^3; \mathbb{C})$ of a
single structureless $3\mathrm{D}$ vortex. -/
abbrev MomentumHilbert : Type :=
  MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))

/-- Internal harmonic oscillator Hilbert space $\boldsymbol{H}_b = \ell^2(\mathbb{N}; \mathbb{C})$
describing the vortex core degree of freedom. -/
abbrev OscillatorHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Standard orthonormal Fock basis ket $|n\rangle \in \boldsymbol{H}_b$ for $n \in \mathbb{N}$. -/
def oscKet (n : ℕ) : OscillatorHilbert := lp.single 2 n (1 : ℂ)

/-- Unfolding lemma for `oscKet`. -/
theorem oscKet_def (n : ℕ) : oscKet n = lp.single 2 n (1 : ℂ) := by rfl

/-- Coordinate evaluation of `oscKet`. -/
@[simp] theorem oscKet_apply (n m : ℕ) : oscKet n m = if m = n then (1 : ℂ) else 0 := by
  rw [oscKet_def, lp.coeFn_single]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

/-- Orthonormality inner product of `oscKet` basis vectors. -/
@[simp] theorem inner_oscKet (m n : ℕ) :
    ⟪oscKet m, oscKet n⟫_ℂ = if m = n then (1 : ℂ) else 0 := by
  rw [oscKet_def, oscKet_def, lp.inner_single_left, lp.coeFn_single]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

/-- Unit norm of each Fock basis ket `oscKet n`. -/
@[simp] theorem norm_oscKet (n : ℕ) : ‖oscKet n‖ = 1 := by
  rw [oscKet_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

/-- The Fock kets `(oscKet n)_n` form an orthonormal family in `OscillatorHilbert`. -/
theorem orthonormal_oscKet : Orthonormal ℂ oscKet := by
  rw [orthonormal_iff_ite]; exact inner_oscKet

private lemma symSector_complex_eq_smul (n : ℕ) (ψ : SymmetricFock.SymSector ℂ n) :
    ψ = ⟪SymmetricFock.symPow n (1 : ℂ), ψ⟫_ℂ • SymmetricFock.symPow n (1 : ℂ) := by
  have hclm : ContinuousLinearMap.id ℂ (SymmetricFock.SymSector ℂ n) =
      (innerSL ℂ (SymmetricFock.symPow n (1 : ℂ))).smulRight
        (SymmetricFock.symPow n (1 : ℂ)) := by
    refine SymmetricFock.ext_symSector_clm fun z ↦ ?_
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, SymmetricFock.inner_symPow]
    have hz : z = z • (1 : ℂ) := ((smul_eq_mul z 1).trans (mul_one z)).symm
    conv_lhs => rw [hz, SymmetricFock.symPow_smul]
    simp
  exact DFunLike.congr_fun hclm ψ

private lemma memℓp_oscillatorFock_toFun (f : OscillatorHilbert) :
    Memℓp (fun n : ℕ ↦ f n • SymmetricFock.symPow n (1 : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hf : Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) := by
    simpa using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  exact hf.congr fun n ↦ by rw [norm_smul, SymmetricFock.norm_symPow, norm_one, one_pow, mul_one]

private lemma memℓp_oscillatorFock_invFun (Ψ : SymmetricFock.SymFock ℂ) :
    Memℓp (fun n : ℕ ↦ ⟪SymmetricFock.symPow n (1 : ℂ), Ψ n⟫_ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hΨ : Summable (fun n : ℕ ↦ ‖Ψ n‖ ^ 2) := by
    simpa using (lp.memℓp Ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine hΨ.congr fun n ↦ ?_
  have hcoord := symSector_complex_eq_smul n (Ψ n)
  conv_lhs => rw [hcoord, norm_smul, SymmetricFock.norm_symPow, norm_one, one_pow, mul_one]

/-- Canonical unitary equivalence between `OscillatorHilbert` and `SymmetricFock.SymFock ℂ`. -/
def oscillatorFockEquiv : OscillatorHilbert ≃ₗᵢ[ℂ] SymmetricFock.SymFock ℂ where
  toFun f := ⟨fun n ↦ f n • SymmetricFock.symPow n (1 : ℂ), memℓp_oscillatorFock_toFun f⟩
  invFun Ψ := ⟨fun n ↦ ⟪SymmetricFock.symPow n (1 : ℂ), Ψ n⟫_ℂ, memℓp_oscillatorFock_invFun Ψ⟩
  map_add' f g := lp.ext (funext fun n ↦ by
    change (f + g) n • SymmetricFock.symPow n (1 : ℂ) =
      f n • SymmetricFock.symPow n (1 : ℂ) + g n • SymmetricFock.symPow n (1 : ℂ)
    rw [lp.coeFn_add, Pi.add_apply, add_smul])
  map_smul' c f := lp.ext (funext fun n ↦ by
    change (c • f) n • SymmetricFock.symPow n (1 : ℂ) =
      c • (f n • SymmetricFock.symPow n (1 : ℂ))
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul])
  left_inv f := lp.ext (funext fun n ↦ by
    change ⟪SymmetricFock.symPow n (1 : ℂ), f n • SymmetricFock.symPow n (1 : ℂ)⟫_ℂ = f n
    rw [inner_smul_right, SymmetricFock.inner_symPow]; simp)
  right_inv Ψ := lp.ext (funext fun n ↦ (symSector_complex_eq_smul n (Ψ n)).symm)
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), SymmetricFock.lp_norm_sq_eq_tsum,
      SymmetricFock.lp_norm_sq_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ‖f n • SymmetricFock.symPow n (1 : ℂ)‖ ^ 2 = ‖f n‖ ^ 2
    rw [norm_smul, SymmetricFock.norm_symPow, norm_one, one_pow, mul_one]

/-- Unfolding lemma for `oscillatorFockEquiv`. -/
theorem oscillatorFockEquiv_def (f : OscillatorHilbert) (n : ℕ) :
    oscillatorFockEquiv f n = f n • SymmetricFock.symPow n (1 : ℂ) := by rfl

/-- Sector-component formula for `oscillatorFockEquiv`. -/
@[simp] theorem oscillatorFockEquiv_apply (f : OscillatorHilbert) (n : ℕ) :
    oscillatorFockEquiv f n = f n • SymmetricFock.symPow n (1 : ℂ) := by rfl

/-- Inverse sector-component formula for `oscillatorFockEquiv`. -/
@[simp] theorem oscillatorFockEquiv_symm_apply (Ψ : SymmetricFock.SymFock ℂ) (n : ℕ) :
    oscillatorFockEquiv.symm Ψ n = ⟪SymmetricFock.symPow n (1 : ℂ), Ψ n⟫_ℂ := by rfl

/-- Image of `oscKet n` under `oscillatorFockEquiv`. -/
@[simp] theorem oscillatorFockEquiv_oscKet (n : ℕ) :
    oscillatorFockEquiv (oscKet n) =
      SymmetricFock.sectorIncl n (SymmetricFock.symPow n (1 : ℂ)) := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [oscillatorFockEquiv_apply, oscKet_apply]
  rcases eq_or_ne m n with rfl | h
  · simp
  · simp [SymmetricFock.sectorIncl_apply_of_ne h, h]

/-- Inverse image of the $n$-particle sector basis vector under `oscillatorFockEquiv`. -/
@[simp] theorem oscillatorFockEquiv_symm_sectorIncl (n : ℕ) :
    oscillatorFockEquiv.symm (SymmetricFock.sectorIncl n (SymmetricFock.symPow n (1 : ℂ))) =
      oscKet n := by
  rw [← oscillatorFockEquiv_oscKet, oscillatorFockEquiv.symm_apply_apply]

/-- Identification of `oscKet 0` with the Fock vacuum under `oscillatorFockEquiv`. -/
theorem oscillatorFockEquiv_oscKet_zero :
    oscillatorFockEquiv (oscKet 0) = (SymmetricFock.vacuum : SymmetricFock.SymFock ℂ) := by
  rw [oscillatorFockEquiv_oscKet, SymmetricFock.vacuum_def,
    SymmetricFock.symPow_zero_eq_const (1 : ℂ) (0 : ℂ)]

/-- Internal harmonic oscillator number operator $\hat{N}_b = \hat{b}^+ \hat{b}$ on
`OscillatorHilbert`. -/
def oscNumberOp : OscillatorHilbert →ₗ.[ℂ] OscillatorHilbert :=
  LinearPMap.unitaryConj oscillatorFockEquiv.symm (SymmetricFock.numberOp (H := ℂ))

/-- Unfolding lemma for `oscNumberOp`. -/
theorem oscNumberOp_def :
    oscNumberOp =
      LinearPMap.unitaryConj oscillatorFockEquiv.symm (SymmetricFock.numberOp (H := ℂ)) := by rfl

/-- Internal harmonic oscillator annihilation operator $\hat{b}$ on `OscillatorHilbert`. -/
def oscAnnihilOp : OscillatorHilbert →ₗ.[ℂ] OscillatorHilbert :=
  LinearPMap.unitaryConj oscillatorFockEquiv.symm (SymmetricFock.annihilOp (1 : ℂ))

/-- Unfolding lemma for `oscAnnihilOp`. -/
theorem oscAnnihilOp_def :
    oscAnnihilOp =
      LinearPMap.unitaryConj oscillatorFockEquiv.symm (SymmetricFock.annihilOp (1 : ℂ)) := by rfl

/-- Internal harmonic oscillator creation operator $\hat{b}^+$ on `OscillatorHilbert`. -/
def oscCreateOp : OscillatorHilbert →ₗ.[ℂ] OscillatorHilbert :=
  LinearPMap.unitaryConj oscillatorFockEquiv.symm (SymmetricFock.createOp (1 : ℂ))

/-- Unfolding lemma for `oscCreateOp`. -/
theorem oscCreateOp_def :
    oscCreateOp =
      LinearPMap.unitaryConj oscillatorFockEquiv.symm (SymmetricFock.createOp (1 : ℂ)) := by rfl

/-- Self-adjointness of `oscNumberOp`. -/
theorem isSelfAdjoint_oscNumberOp : IsSelfAdjoint oscNumberOp :=
  LinearPMap.isSelfAdjoint_unitaryConj (SymmetricFock.isSelfAdjoint_numberOp (H := ℂ))

/-- Domain inclusion $\mathcal{D}(\hat{N}_b) \subseteq \mathcal{D}(\hat{b})$. -/
theorem oscNumberOp_domain_le_oscAnnihilOp_domain :
    oscNumberOp.domain ≤ oscAnnihilOp.domain := by
  intro ψ hψ
  rw [oscAnnihilOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    SymmetricFock.annihilOp_domain]
  rw [oscNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm] at hψ
  exact SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ

/-- Domain inclusion $\mathcal{D}(\hat{N}_b) \subseteq \mathcal{D}(\hat{b}^+)$. -/
theorem oscNumberOp_domain_le_oscCreateOp_domain :
    oscNumberOp.domain ≤ oscCreateOp.domain := by
  intro ψ hψ
  rw [oscCreateOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    SymmetricFock.createOp_domain]
  rw [oscNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm] at hψ
  exact SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ

/-- Every Fock basis ket `oscKet n` lies in `oscNumberOp.domain`. -/
theorem oscKet_mem_oscNumberOp_domain (n : ℕ) : oscKet n ∈ oscNumberOp.domain := by
  rw [oscNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    oscillatorFockEquiv_oscKet, SymmetricFock.numberOp_def, SymmetricFock.fockWeightOp_domain]
  exact SymmetricFock.sectorIncl_mem_fockWeightDomain _ n _

/-- Every Fock basis ket `oscKet n` lies in `oscAnnihilOp.domain`. -/
theorem oscKet_mem_oscAnnihilOp_domain (n : ℕ) : oscKet n ∈ oscAnnihilOp.domain :=
  oscNumberOp_domain_le_oscAnnihilOp_domain (oscKet_mem_oscNumberOp_domain n)

/-- Every Fock basis ket `oscKet n` lies in `oscCreateOp.domain`. -/
theorem oscKet_mem_oscCreateOp_domain (n : ℕ) : oscKet n ∈ oscCreateOp.domain :=
  oscNumberOp_domain_le_oscCreateOp_domain (oscKet_mem_oscNumberOp_domain n)

private lemma oscAnnihilOp_eq_symm (ψ : OscillatorHilbert) (h1 : ψ ∈ oscAnnihilOp.domain)
    (h2 : oscillatorFockEquiv ψ ∈ (SymmetricFock.annihilOp (1 : ℂ)).domain) :
    oscAnnihilOp ⟨ψ, h1⟩ = oscillatorFockEquiv.symm
      (SymmetricFock.annihilOp (1 : ℂ) ⟨oscillatorFockEquiv ψ, h2⟩) := by
  change LinearPMap.unitaryConj oscillatorFockEquiv.symm (SymmetricFock.annihilOp (1 : ℂ))
      ⟨ψ, h1⟩ = _
  rw [LinearPMap.unitaryConj_apply]
  exact congrArg oscillatorFockEquiv.symm
    (congrArg (SymmetricFock.annihilOp (1 : ℂ)) (Subtype.ext rfl))

private lemma oscCreateOp_eq_symm (ψ : OscillatorHilbert) (h1 : ψ ∈ oscCreateOp.domain)
    (h2 : oscillatorFockEquiv ψ ∈ (SymmetricFock.createOp (1 : ℂ)).domain) :
    oscCreateOp ⟨ψ, h1⟩ = oscillatorFockEquiv.symm
      (SymmetricFock.createOp (1 : ℂ) ⟨oscillatorFockEquiv ψ, h2⟩) := by
  change LinearPMap.unitaryConj oscillatorFockEquiv.symm (SymmetricFock.createOp (1 : ℂ))
      ⟨ψ, h1⟩ = _
  rw [LinearPMap.unitaryConj_apply]
  exact congrArg oscillatorFockEquiv.symm
    (congrArg (SymmetricFock.createOp (1 : ℂ)) (Subtype.ext rfl))

/-- Action of the number operator on Fock basis kets: $\hat{N}_b |n\rangle = n |n\rangle$. -/
@[simp] theorem oscNumberOp_oscKet (n : ℕ) :
    oscNumberOp ⟨oscKet n, oscKet_mem_oscNumberOp_domain n⟩ = (n : ℂ) • oscKet n := by
  have hmem : oscillatorFockEquiv (oscKet n) ∈ (SymmetricFock.numberOp (H := ℂ)).domain := by
    rw [oscillatorFockEquiv_oscKet, SymmetricFock.numberOp_def, SymmetricFock.fockWeightOp_domain]
    exact SymmetricFock.sectorIncl_mem_fockWeightDomain _ n _
  let y : (SymmetricFock.numberOp (H := ℂ)).domain := ⟨oscillatorFockEquiv (oscKet n), hmem⟩
  have hdom := LinearPMap.map_mem_unitaryConj_domain oscillatorFockEquiv.symm
    (SymmetricFock.numberOp (H := ℂ)) y
  have h1 : oscNumberOp ⟨oscKet n, oscKet_mem_oscNumberOp_domain n⟩ =
      oscNumberOp ⟨oscillatorFockEquiv.symm y, hdom⟩ :=
    congrArg oscNumberOp (Subtype.ext (oscillatorFockEquiv.symm_apply_apply (oscKet n)).symm)
  rw [h1, SymmetricFock.linearPMap_congr_apply oscNumberOp_def hdom hdom,
    LinearPMap.unitaryConj_apply_map oscillatorFockEquiv.symm (SymmetricFock.numberOp (H := ℂ)) y]
  have hnum : SymmetricFock.numberOp (H := ℂ) y = (n : ℂ) • oscillatorFockEquiv (oscKet n) := by
    refine lp.ext (funext fun k ↦ ?_)
    dsimp only [y]; rw [SymmetricFock.numberOp_apply]
    change (k : ℂ) • (oscillatorFockEquiv (oscKet n) k) =
      ((n : ℂ) • oscillatorFockEquiv (oscKet n)) k
    rw [oscillatorFockEquiv_oscKet, lp.coeFn_smul, Pi.smul_apply]
    rcases eq_or_ne k n with rfl | h
    · simp
    · simp [SymmetricFock.sectorIncl_apply_of_ne h]
  rw [hnum, map_smul, oscillatorFockEquiv.symm_apply_apply]

/-- Annihilation of the oscillator ground state: $\hat{b} |0_b\rangle = 0$. -/
@[simp] theorem oscAnnihilOp_zero :
    oscAnnihilOp ⟨oscKet 0, oscKet_mem_oscAnnihilOp_domain 0⟩ = 0 := by
  let y : (SymmetricFock.annihilOp (1 : ℂ)).domain :=
    ⟨SymmetricFock.vacuum, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩
  have hdom := LinearPMap.map_mem_unitaryConj_domain oscillatorFockEquiv.symm
    (SymmetricFock.annihilOp (1 : ℂ)) y
  have hsub : oscKet 0 = oscillatorFockEquiv.symm y := by
    change oscKet 0 = oscillatorFockEquiv.symm (SymmetricFock.vacuum : SymmetricFock.SymFock ℂ)
    rw [← oscillatorFockEquiv_oscKet_zero, oscillatorFockEquiv.symm_apply_apply]
  have h1 : oscAnnihilOp ⟨oscKet 0, oscKet_mem_oscAnnihilOp_domain 0⟩ =
      oscAnnihilOp ⟨oscillatorFockEquiv.symm y, hdom⟩ := congrArg oscAnnihilOp (Subtype.ext hsub)
  rw [h1, SymmetricFock.linearPMap_congr_apply oscAnnihilOp_def hdom hdom,
    LinearPMap.unitaryConj_apply_map oscillatorFockEquiv.symm
      (SymmetricFock.annihilOp (1 : ℂ)) y, SymmetricFock.annihilOp_vacuum (1 : ℂ), map_zero]

/-- Lowering action on excited Fock kets: $\hat{b} |n + 1\rangle = \sqrt{n + 1} |n\rangle$. -/
@[simp] theorem oscAnnihilOp_succ (n : ℕ) :
    oscAnnihilOp ⟨oscKet (n + 1), oscKet_mem_oscAnnihilOp_domain (n + 1)⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • oscKet n := by
  have hmem : oscillatorFockEquiv (oscKet (n + 1)) ∈
      (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [oscillatorFockEquiv_oscKet]
    exact SymmetricFock.numberOp_domain_le_numberOpSqrt_domain
      (SymmetricFock.sectorIncl_mem_fockWeightDomain _ (n + 1) _)
  rw [oscAnnihilOp_eq_symm (oscKet (n + 1)) (oscKet_mem_oscAnnihilOp_domain (n + 1)) hmem]
  have han : SymmetricFock.annihilOp (1 : ℂ) ⟨oscillatorFockEquiv (oscKet (n + 1)), hmem⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • oscillatorFockEquiv (oscKet n) := by
    refine lp.ext (funext fun k ↦ ?_)
    change SymmetricFock.annihilSector k (1 : ℂ) (oscillatorFockEquiv (oscKet (n + 1)) (k + 1)) =
      (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • oscillatorFockEquiv (oscKet n)) k
    rw [oscillatorFockEquiv_oscKet, oscillatorFockEquiv_oscKet, lp.coeFn_smul, Pi.smul_apply]
    rcases eq_or_ne k n with rfl | h
    · simp
    · simp [SymmetricFock.sectorIncl_apply_of_ne (fun h1 ↦ h (Nat.succ.inj h1)),
        SymmetricFock.sectorIncl_apply_of_ne h]
  rw [han, map_smul, oscillatorFockEquiv.symm_apply_apply]

/-- Raising action on Fock kets: $\hat{b}^+ |n\rangle = \sqrt{n + 1} |n + 1\rangle$. -/
@[simp] theorem oscCreateOp_oscKet (n : ℕ) :
    oscCreateOp ⟨oscKet n, oscKet_mem_oscCreateOp_domain n⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • oscKet (n + 1) := by
  have hmem : oscillatorFockEquiv (oscKet n) ∈ (SymmetricFock.numberOpSqrt (H := ℂ)).domain := by
    rw [oscillatorFockEquiv_oscKet]
    exact SymmetricFock.numberOp_domain_le_numberOpSqrt_domain
      (SymmetricFock.sectorIncl_mem_fockWeightDomain _ n _)
  rw [oscCreateOp_eq_symm (oscKet n) (oscKet_mem_oscCreateOp_domain n) hmem]
  have hcr : SymmetricFock.createOp (1 : ℂ) ⟨oscillatorFockEquiv (oscKet n), hmem⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • oscillatorFockEquiv (oscKet (n + 1)) := by
    refine lp.ext (funext fun k ↦ ?_)
    cases k with
    | zero =>
      change (0 : SymmetricFock.SymSector ℂ 0) =
        (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • oscillatorFockEquiv (oscKet (n + 1))) 0
      rw [oscillatorFockEquiv_oscKet, lp.coeFn_smul, Pi.smul_apply,
        SymmetricFock.sectorIncl_apply_of_ne (Nat.succ_ne_zero n).symm, smul_zero]
    | succ m =>
      change SymmetricFock.createSector m (1 : ℂ) (oscillatorFockEquiv (oscKet n) m) =
        (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • oscillatorFockEquiv (oscKet (n + 1))) (m + 1)
      rw [oscillatorFockEquiv_oscKet, oscillatorFockEquiv_oscKet, lp.coeFn_smul, Pi.smul_apply]
      rcases eq_or_ne m n with rfl | h
      · simp
      · simp [SymmetricFock.sectorIncl_apply_of_ne h,
          SymmetricFock.sectorIncl_apply_of_ne (fun h1 ↦ h (Nat.succ.inj h1))]
  rw [hcr, map_smul, oscillatorFockEquiv.symm_apply_apply]

private def iterOscCreateAux :
    ∀ n : ℕ, Σ' ψ : OscillatorHilbert, ψ = ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • oscKet n
  | 0 => ⟨oscKet 0, by simp⟩
  | n + 1 =>
    let ⟨ψ, hψ⟩ := iterOscCreateAux n
    have hdom : ψ ∈ oscCreateOp.domain := by
      rw [hψ]; exact oscCreateOp.domain.smul_mem _ (oscKet_mem_oscCreateOp_domain n)
    ⟨oscCreateOp ⟨ψ, hdom⟩, by
      have harg : (⟨ψ, hdom⟩ : oscCreateOp.domain) =
          ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) •
            ⟨oscKet n, oscKet_mem_oscCreateOp_domain n⟩ := Subtype.ext hψ
      rw [harg, oscCreateOp.map_smul, oscCreateOp_oscKet, smul_smul, Nat.factorial_succ]
      congr 1; push_cast; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      congr 2; ring⟩

/-- Iterated creation action $(\hat{b}^+)^n |0_b\rangle$ on the oscillator ground state. -/
def iterOscCreateKet (n : ℕ) : OscillatorHilbert := (iterOscCreateAux n).1

/-- Zero-fold iterated creation reproduces the oscillator ground state `oscKet 0`. -/
@[simp] theorem iterOscCreateKet_zero : iterOscCreateKet 0 = oscKet 0 := by rfl

/-- Explicit normalization formula $(\hat{b}^+)^n |0_b\rangle = \sqrt{n!}\, |n\rangle$. -/
theorem iterOscCreateKet_eq_smul_oscKet (n : ℕ) :
    iterOscCreateKet n = ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • oscKet n :=
  (iterOscCreateAux n).2

/-- Step relation $(\hat{b}^+)^{n+1} |0_b\rangle = \hat{b}^+ ((\hat{b}^+)^n |0_b\rangle)$. -/
theorem iterOscCreateKet_succ (n : ℕ) :
    ∃ h : iterOscCreateKet n ∈ oscCreateOp.domain,
      iterOscCreateKet (n + 1) = oscCreateOp ⟨iterOscCreateKet n, h⟩ := by
  have hdom : iterOscCreateKet n ∈ oscCreateOp.domain := by
    rw [iterOscCreateKet_eq_smul_oscKet]
    exact oscCreateOp.domain.smul_mem _ (oscKet_mem_oscCreateOp_domain n)
  exact ⟨hdom, congrArg oscCreateOp (Subtype.ext rfl)⟩

/-- Fock basis generation formula $|n\rangle = \frac{1}{\sqrt{n!}} (\hat{b}^+)^n |0_b\rangle$. -/
theorem oscKet_eq_iter_oscCreateOp (n : ℕ) :
    oscKet n = (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • iterOscCreateKet n := by
  rw [iterOscCreateKet_eq_smul_oscKet, smul_smul]
  have hne : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by exact_mod_cast hne), Complex.ofReal_one, one_smul]

/-- Formal adjointness `⟪oscAnnihilOp ψ, φ⟫_ℂ = ⟪ψ, oscCreateOp φ⟫_ℂ`. -/
theorem oscAnnihilOp_isFormalAdjoint_oscCreateOp : oscAnnihilOp.IsFormalAdjoint oscCreateOp := by
  intro ψ φ
  have hψ : oscillatorFockEquiv (ψ : OscillatorHilbert) ∈
      (SymmetricFock.annihilOp (1 : ℂ)).domain := by
    have h : (ψ : OscillatorHilbert) ∈
        (LinearPMap.unitaryConj oscillatorFockEquiv.symm
          (SymmetricFock.annihilOp (1 : ℂ))).domain := ψ.2
    rwa [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm] at h
  have hφ : oscillatorFockEquiv (φ : OscillatorHilbert) ∈
      (SymmetricFock.createOp (1 : ℂ)).domain := by
    have h : (φ : OscillatorHilbert) ∈
        (LinearPMap.unitaryConj oscillatorFockEquiv.symm
          (SymmetricFock.createOp (1 : ℂ))).domain := φ.2
    rwa [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm] at h
  rw [oscAnnihilOp_eq_symm (ψ : OscillatorHilbert) ψ.2 hψ,
    oscCreateOp_eq_symm (φ : OscillatorHilbert) φ.2 hφ]
  calc
    ⟪oscillatorFockEquiv.symm (SymmetricFock.annihilOp (1 : ℂ)
        ⟨oscillatorFockEquiv (ψ : OscillatorHilbert), hψ⟩), (φ : OscillatorHilbert)⟫_ℂ
      = ⟪SymmetricFock.annihilOp (1 : ℂ) ⟨oscillatorFockEquiv (ψ : OscillatorHilbert), hψ⟩,
          oscillatorFockEquiv (φ : OscillatorHilbert)⟫_ℂ := by
        simpa [oscillatorFockEquiv.apply_symm_apply] using
          (oscillatorFockEquiv.symm.inner_map_map
            (SymmetricFock.annihilOp (1 : ℂ) ⟨oscillatorFockEquiv (ψ : OscillatorHilbert), hψ⟩)
            (oscillatorFockEquiv (φ : OscillatorHilbert)))
    _ = ⟪oscillatorFockEquiv (ψ : OscillatorHilbert),
          SymmetricFock.createOp (1 : ℂ) ⟨oscillatorFockEquiv (φ : OscillatorHilbert), hφ⟩⟫_ℂ :=
        SymmetricFock.inner_annihilOp_eq_inner_createOp (1 : ℂ)
          ⟨oscillatorFockEquiv (ψ : OscillatorHilbert), hψ⟩
          ⟨oscillatorFockEquiv (φ : OscillatorHilbert), hφ⟩
    _ = ⟪(ψ : OscillatorHilbert), oscillatorFockEquiv.symm (SymmetricFock.createOp (1 : ℂ)
          ⟨oscillatorFockEquiv (φ : OscillatorHilbert), hφ⟩)⟫_ℂ := by
        simpa [oscillatorFockEquiv.apply_symm_apply] using
          (oscillatorFockEquiv.symm.inner_map_map
            (oscillatorFockEquiv (ψ : OscillatorHilbert))
            (SymmetricFock.createOp (1 : ℂ) ⟨oscillatorFockEquiv (φ : OscillatorHilbert), hφ⟩)).symm

/-- `oscAnnihilOp` maps `oscNumberOp.domain` into `oscCreateOp.domain`. -/
theorem oscAnnihilOp_mem_oscCreateOp_domain {ψ : OscillatorHilbert}
    (hψ : ψ ∈ oscNumberOp.domain) :
    oscAnnihilOp ⟨ψ, oscNumberOp_domain_le_oscAnnihilOp_domain hψ⟩ ∈ oscCreateOp.domain := by
  rw [oscCreateOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    SymmetricFock.createOp_domain]
  have hψ' : oscillatorFockEquiv ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain := by
    rwa [oscNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm] at hψ
  rw [oscAnnihilOp_eq_symm ψ (oscNumberOp_domain_le_oscAnnihilOp_domain hψ)
      (SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ'),
    oscillatorFockEquiv.apply_symm_apply]
  exact SymmetricFock.annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hψ'

/-- `oscCreateOp` maps `oscNumberOp.domain` into `oscAnnihilOp.domain`. -/
theorem oscCreateOp_mem_oscAnnihilOp_domain {ψ : OscillatorHilbert}
    (hψ : ψ ∈ oscNumberOp.domain) :
    oscCreateOp ⟨ψ, oscNumberOp_domain_le_oscCreateOp_domain hψ⟩ ∈ oscAnnihilOp.domain := by
  rw [oscAnnihilOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    SymmetricFock.annihilOp_domain]
  have hψ' : oscillatorFockEquiv ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain := by
    rwa [oscNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm] at hψ
  rw [oscCreateOp_eq_symm ψ (oscNumberOp_domain_le_oscCreateOp_domain hψ)
      (SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ'),
    oscillatorFockEquiv.apply_symm_apply]
  exact SymmetricFock.createOp_mem_numberOpSqrt_domain (1 : ℂ) hψ'

/-- Canonical commutation relation $[\hat{b}, \hat{b}^+] \psi = \psi$ on
$\mathcal{D}(\hat{N}_b)$. -/
theorem oscCommutator_eq_id {ψ : OscillatorHilbert} (hψ : ψ ∈ oscNumberOp.domain) :
    oscAnnihilOp ⟨oscCreateOp ⟨ψ, oscNumberOp_domain_le_oscCreateOp_domain hψ⟩,
        oscCreateOp_mem_oscAnnihilOp_domain hψ⟩ -
      oscCreateOp ⟨oscAnnihilOp ⟨ψ, oscNumberOp_domain_le_oscAnnihilOp_domain hψ⟩,
        oscAnnihilOp_mem_oscCreateOp_domain hψ⟩ = ψ := by
  have hψ' : oscillatorFockEquiv ψ ∈ (SymmetricFock.numberOp (H := ℂ)).domain := by
    rwa [oscNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm] at hψ
  have hccr := SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp (1 : ℂ) (1 : ℂ) hψ'
  simp only [inner_self_eq_norm_sq_to_K, norm_one, one_pow, RCLike.ofReal_one, one_smul] at hccr
  apply oscillatorFockEquiv.injective; rw [map_sub]
  have hcr_eq : oscillatorFockEquiv
      (oscCreateOp ⟨ψ, oscNumberOp_domain_le_oscCreateOp_domain hψ⟩) =
      SymmetricFock.createOp (1 : ℂ)
        ⟨oscillatorFockEquiv ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ'⟩ := by
    rw [oscCreateOp_eq_symm ψ (oscNumberOp_domain_le_oscCreateOp_domain hψ)
      (SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ'),
      oscillatorFockEquiv.apply_symm_apply]
  have han_eq : oscillatorFockEquiv
      (oscAnnihilOp ⟨ψ, oscNumberOp_domain_le_oscAnnihilOp_domain hψ⟩) =
      SymmetricFock.annihilOp (1 : ℂ)
        ⟨oscillatorFockEquiv ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ'⟩ := by
    rw [oscAnnihilOp_eq_symm ψ (oscNumberOp_domain_le_oscAnnihilOp_domain hψ)
      (SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ'),
      oscillatorFockEquiv.apply_symm_apply]
  have h1 : oscillatorFockEquiv (oscAnnihilOp
      ⟨oscCreateOp ⟨ψ, oscNumberOp_domain_le_oscCreateOp_domain hψ⟩,
        oscCreateOp_mem_oscAnnihilOp_domain hψ⟩) =
      SymmetricFock.annihilOp (1 : ℂ) ⟨SymmetricFock.createOp (1 : ℂ)
        ⟨oscillatorFockEquiv ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ'⟩,
        SymmetricFock.createOp_mem_numberOpSqrt_domain (1 : ℂ) hψ'⟩ := by
    have hdom_a : oscillatorFockEquiv
        (oscCreateOp ⟨ψ, oscNumberOp_domain_le_oscCreateOp_domain hψ⟩) ∈
        (SymmetricFock.annihilOp (1 : ℂ)).domain := by
      rw [hcr_eq]; exact SymmetricFock.createOp_mem_numberOpSqrt_domain (1 : ℂ) hψ'
    rw [oscAnnihilOp_eq_symm _ (oscCreateOp_mem_oscAnnihilOp_domain hψ) hdom_a,
      oscillatorFockEquiv.apply_symm_apply]
    exact congrArg (SymmetricFock.annihilOp (1 : ℂ)) (Subtype.ext hcr_eq)
  have h2 : oscillatorFockEquiv (oscCreateOp
      ⟨oscAnnihilOp ⟨ψ, oscNumberOp_domain_le_oscAnnihilOp_domain hψ⟩,
        oscAnnihilOp_mem_oscCreateOp_domain hψ⟩) =
      SymmetricFock.createOp (1 : ℂ) ⟨SymmetricFock.annihilOp (1 : ℂ)
        ⟨oscillatorFockEquiv ψ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hψ'⟩,
        SymmetricFock.annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hψ'⟩ := by
    have hdom_c : oscillatorFockEquiv
        (oscAnnihilOp ⟨ψ, oscNumberOp_domain_le_oscAnnihilOp_domain hψ⟩) ∈
        (SymmetricFock.createOp (1 : ℂ)).domain := by
      rw [han_eq]; exact SymmetricFock.annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hψ'
    rw [oscCreateOp_eq_symm _ (oscAnnihilOp_mem_oscCreateOp_domain hψ) hdom_c,
      oscillatorFockEquiv.apply_symm_apply]
    exact congrArg (SymmetricFock.createOp (1 : ℂ)) (Subtype.ext han_eq)
  rw [h1, h2, hccr]

/-- Completed single-vortex Hilbert space
$\boldsymbol{H}_1 = \boldsymbol{H}_{pq} \widehat{\otimes} \boldsymbol{H}_b$. -/
abbrev SingleVortexHilbert : Type :=
  UniformSpace.Completion (MomentumHilbert ⊗[ℂ] OscillatorHilbert)

/-- Product state $\varphi \otimes \chi \in \boldsymbol{H}_1$ formed from a momentum wavefunction
$\varphi \in \boldsymbol{H}_{pq}$ and an internal oscillator state $\chi \in \boldsymbol{H}_b$. -/
def singleVortexKet (φ : MomentumHilbert) (χ : OscillatorHilbert) : SingleVortexHilbert :=
  ((φ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) : SingleVortexHilbert)

/-- Unfolding lemma for `singleVortexKet`. -/
theorem singleVortexKet_def (φ : MomentumHilbert) (χ : OscillatorHilbert) :
    singleVortexKet φ χ =
      ((φ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) : SingleVortexHilbert) := by rfl

/-- Coercion of a pure tensor in `MomentumHilbert ⊗[ℂ] OscillatorHilbert` equals
`singleVortexKet`. -/
@[simp] theorem coe_tmul_eq_singleVortexKet (φ : MomentumHilbert) (χ : OscillatorHilbert) :
    ((φ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) : SingleVortexHilbert) =
      singleVortexKet φ χ := by rfl

/-- Inner product of two single-vortex product kets. -/
@[simp] theorem inner_singleVortexKet (φ₁ φ₂ : MomentumHilbert) (χ₁ χ₂ : OscillatorHilbert) :
    ⟪singleVortexKet φ₁ χ₁, singleVortexKet φ₂ χ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ * ⟪χ₁, χ₂⟫_ℂ := by
  rw [singleVortexKet_def, singleVortexKet_def, UniformSpace.Completion.inner_coe,
    TensorProduct.inner_tmul]

/-- Norm of a single-vortex product ket. -/
@[simp] theorem norm_singleVortexKet (φ : MomentumHilbert) (χ : OscillatorHilbert) :
    ‖singleVortexKet φ χ‖ = ‖φ‖ * ‖χ‖ := by
  rw [singleVortexKet_def, UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]

/-- Left additivity of `singleVortexKet`. -/
theorem singleVortexKet_add_left (φ₁ φ₂ : MomentumHilbert) (χ : OscillatorHilbert) :
    singleVortexKet (φ₁ + φ₂) χ = singleVortexKet φ₁ χ + singleVortexKet φ₂ χ := by
  rw [singleVortexKet_def, singleVortexKet_def, singleVortexKet_def, TensorProduct.add_tmul,
    UniformSpace.Completion.coe_add]

/-- Right additivity of `singleVortexKet`. -/
theorem singleVortexKet_add_right (φ : MomentumHilbert) (χ₁ χ₂ : OscillatorHilbert) :
    singleVortexKet φ (χ₁ + χ₂) = singleVortexKet φ χ₁ + singleVortexKet φ χ₂ := by
  rw [singleVortexKet_def, singleVortexKet_def, singleVortexKet_def, TensorProduct.tmul_add,
    UniformSpace.Completion.coe_add]

/-- Left homogeneity of `singleVortexKet`. -/
@[simp] theorem singleVortexKet_smul_left (c : ℂ) (φ : MomentumHilbert) (χ : OscillatorHilbert) :
    singleVortexKet (c • φ) χ = c • singleVortexKet φ χ :=
  UniformSpace.Completion.toComplL.map_smul c (φ ⊗ₜ[ℂ] χ)

/-- Right homogeneity of `singleVortexKet`. -/
@[simp] theorem singleVortexKet_smul_right (c : ℂ) (φ : MomentumHilbert) (χ : OscillatorHilbert) :
    singleVortexKet φ (c • χ) = c • singleVortexKet φ χ := by
  rw [singleVortexKet_def, ← TensorProduct.smul_tmul]
  exact UniformSpace.Completion.toComplL.map_smul c (φ ⊗ₜ[ℂ] χ)

/-- Left zero property of `singleVortexKet`. -/
@[simp] theorem singleVortexKet_zero_left (χ : OscillatorHilbert) : singleVortexKet 0 χ = 0 := by
  rw [singleVortexKet_def, TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero]

/-- Right zero property of `singleVortexKet`. -/
@[simp] theorem singleVortexKet_zero_right (φ : MomentumHilbert) : singleVortexKet φ 0 = 0 := by
  rw [singleVortexKet_def, TensorProduct.tmul_zero, UniformSpace.Completion.coe_zero]

/-- Isometric embedding $\varphi \mapsto \varphi \otimes |n\rangle$ into `SingleVortexHilbert`. -/
def singleVortexModeIncl (n : ℕ) : MomentumHilbert →ₗᵢ[ℂ] SingleVortexHilbert where
  toFun φ := singleVortexKet φ (oscKet n)
  map_add' φ₁ φ₂ := singleVortexKet_add_left φ₁ φ₂ (oscKet n)
  map_smul' c φ := singleVortexKet_smul_left c φ (oscKet n)
  norm_map' φ := by
    change ‖singleVortexKet φ (oscKet n)‖ = ‖φ‖; rw [norm_singleVortexKet, norm_oscKet, mul_one]

/-- Unfolding lemma for `singleVortexModeIncl`. -/
theorem singleVortexModeIncl_def (n : ℕ) (φ : MomentumHilbert) :
    singleVortexModeIncl n φ = singleVortexKet φ (oscKet n) := by rfl

/-- Evaluation formula for `singleVortexModeIncl`. -/
@[simp] theorem singleVortexModeIncl_apply (n : ℕ) (φ : MomentumHilbert) :
    singleVortexModeIncl n φ = singleVortexKet φ (oscKet n) := by rfl

private theorem orthogonalFamily_singleVortexModeIncl :
    OrthogonalFamily ℂ (fun _ : ℕ ↦ MomentumHilbert) singleVortexModeIncl := by
  intro m n hmn φ₁ φ₂
  rw [singleVortexModeIncl_apply, singleVortexModeIncl_apply, inner_singleVortexKet,
    inner_oscKet m n]
  simp [hmn]

private theorem dense_iSup_range_singleVortexModeIncl :
    ⊤ ≤ (⨆ n : ℕ, LinearMap.range (singleVortexModeIncl n).toLinearMap).topologicalClosure := by
  let K : Submodule ℂ SingleVortexHilbert :=
    (⨆ n : ℕ, LinearMap.range (singleVortexModeIncl n).toLinearMap).topologicalClosure
  intro x _
  refine UniformSpace.Completion.induction_on x (Submodule.isClosed_topologicalClosure _) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul φ χ =>
    let F : OscillatorHilbert →L[ℂ] SingleVortexHilbert :=
      LinearMap.mkContinuous
        { toFun := fun ψ ↦ singleVortexKet φ ψ
          map_add' := singleVortexKet_add_right φ
          map_smul' := fun c ψ ↦ singleVortexKet_smul_right c φ ψ }
        ‖φ‖ fun ψ ↦ by change ‖singleVortexKet φ ψ‖ ≤ ‖φ‖ * ‖ψ‖; rw [norm_singleVortexKet]
    have hsum : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (χ n))
        atTop (𝓝 χ) := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) χ
    have hlim : Tendsto
        (fun s : Finset ℕ ↦ ∑ n ∈ s, F (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (χ n)))
        atTop (𝓝 (F χ)) := by
      simpa only [Function.comp_def, map_sum] using (F.continuous.tendsto χ).comp hsum
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun s ↦ Submodule.le_topologicalClosure _
        (Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ?_))
    refine ⟨χ n • φ, ?_⟩
    change singleVortexModeIncl n (χ n • φ) =
      singleVortexKet φ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (χ n))
    rw [map_smul, singleVortexModeIncl_apply, ← singleVortexKet_smul_right, oscKet_def]
    congr 1; rw [← lp.single_smul, smul_eq_mul, mul_one]
  | add z₁ z₂ hz₁ hz₂ => rw [UniformSpace.Completion.coe_add]; exact K.add_mem hz₁ hz₂

/-- Hilbert-sum decomposition of `SingleVortexHilbert` into oscillator modes. -/
theorem isHilbertSum_singleVortex :
    IsHilbertSum ℂ (fun _ : ℕ ↦ MomentumHilbert) singleVortexModeIncl :=
  IsHilbertSum.mk orthogonalFamily_singleVortexModeIncl dense_iSup_range_singleVortexModeIncl

/-- Unitary equivalence identifying `SingleVortexHilbert` with
$\bigoplus_{n=0}^\infty L^2(\mathbb{R}^3; \mathbb{C})$. -/
def singleVortexEquivLp : SingleVortexHilbert ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ MomentumHilbert) 2 :=
  isHilbertSum_singleVortex.linearIsometryEquiv

/-- Unfolding lemma for `singleVortexEquivLp`. -/
theorem singleVortexEquivLp_def :
    singleVortexEquivLp = isHilbertSum_singleVortex.linearIsometryEquiv := by rfl

/-- Inverse image of a single-mode vector under `singleVortexEquivLp`. -/
@[simp] theorem singleVortexEquivLp_symm_single (n : ℕ) (φ : MomentumHilbert) :
    singleVortexEquivLp.symm (lp.single 2 n φ) = singleVortexKet φ (oscKet n) := by
  rw [singleVortexEquivLp_def, IsHilbertSum.linearIsometryEquiv_symm_apply_single,
    singleVortexModeIncl_apply]

/-- Image of a product ket `singleVortexKet φ (oscKet n)` under `singleVortexEquivLp`. -/
@[simp] theorem singleVortexEquivLp_singleVortexKet_oscKet (φ : MomentumHilbert) (n : ℕ) :
    singleVortexEquivLp (singleVortexKet φ (oscKet n)) = lp.single 2 n φ := by
  rw [← singleVortexEquivLp_symm_single, singleVortexEquivLp.apply_symm_apply]

/-- $n$-th momentum-space mode component $f_n \in L^2(\mathbb{R}^3; \mathbb{C})$ of
$f \in \boldsymbol{H}_1$. -/
def singleVortexMode (f : SingleVortexHilbert) (n : ℕ) : MomentumHilbert := singleVortexEquivLp f n

/-- Unfolding lemma for `singleVortexMode`. -/
theorem singleVortexMode_def (f : SingleVortexHilbert) (n : ℕ) :
    singleVortexMode f n = singleVortexEquivLp f n := by rfl

/-- Mode projection of a pure product ket `singleVortexKet φ χ`. -/
@[simp] theorem singleVortexMode_singleVortexKet (φ : MomentumHilbert) (χ : OscillatorHilbert)
    (n : ℕ) : singleVortexMode (singleVortexKet φ χ) n = χ n • φ := by
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [singleVortexMode_def, ← lp.inner_single_left (𝕜 := ℂ) n ψ (singleVortexEquivLp _)]
  have h1 : ⟪lp.single 2 n ψ, singleVortexEquivLp (singleVortexKet φ χ)⟫_ℂ =
      ⟪singleVortexEquivLp.symm (lp.single 2 n ψ), singleVortexKet φ χ⟫_ℂ := by
    simpa [singleVortexEquivLp.apply_symm_apply] using
      (singleVortexEquivLp.symm.inner_map_map (lp.single 2 n ψ)
        (singleVortexEquivLp (singleVortexKet φ χ))).symm
  rw [h1, singleVortexEquivLp_symm_single, inner_singleVortexKet, inner_smul_right, mul_comm]
  congr 1; simp [oscKet_def, lp.inner_single_left]

/-- Mode decomposition of a single-vortex state in an oscillator basis ket. -/
theorem singleVortexMode_singleVortexKet_oscKet (φ : MomentumHilbert) (m n : ℕ) :
    singleVortexMode (singleVortexKet φ (oscKet m)) n = if n = m then φ else 0 := by
  rw [singleVortexMode_singleVortexKet, oscKet_apply]; split_ifs <;> simp

/-- Parseval norm-square identity $\|f\|_{\boldsymbol{H}_1}^2 =
\sum_{n=0}^\infty \|f_n\|_{L^2(\mathbb{R}^3)}^2$. -/
theorem norm_sq_singleVortex_eq_tsum (f : SingleVortexHilbert) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖singleVortexMode f n‖ ^ 2 := by
  rw [← singleVortexEquivLp.norm_map f, SymmetricFock.lp_norm_sq_eq_tsum]; rfl

end Papers.arxiv_2303_05908

end
