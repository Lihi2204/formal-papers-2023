module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hironobu Yoshida, "Uniqueness of steady
   states of Gorini-Kossakowski-Sudarshan-Lindblad equations: a simple proof", arXiv:2309.00335
   (v1), https://arxiv.org/abs/2309.00335v1, DOI: https://doi.org/10.1103/PhysRevA.109.022218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00335.StrongSymmetry
public import Papers.arxiv_2309_00335.SpinModels
public import Papers.arxiv_2309_00335.TightBinding

/-!
# Sector-Wise Uniqueness of Steady States for XYZ, Compass, and Tight-Binding Models

This module combines Corollary 7 (`cor:sym_2`, `unique_isNESS_in_sector_eq_projector_div_dim`)
with the symmetry-commutant generation theorems for the spin-1/2 XYZ models, the 1D quantum
compass model, and the fermionic tight-binding models to establish uniqueness of the
non-equilibrium steady state in every symmetry sector.

## Main declarations

* `Papers.arxiv_2309_00335.sectorProjector_paritySymmetry_one` and
  `Papers.arxiv_2309_00335.sectorProjector_paritySymmetry_neg_one`: explicit formulas
  $P_\pm = \frac{1}{2}(\mathbb{I} \pm S)$ for the $\mathbb{Z}_2$ parity sector projectors.
* `Papers.arxiv_2309_00335.generalXYZ_unique_isNESS_in_sector`: uniqueness of $\rho^\pm =
  (\mathbb{I} \pm S)/2^{|V|}$ in $\mathcal{B}_{+,+}$ and $\mathcal{B}_{-,-}$ for the XYZ model
  with bulk dephasing on any connected finite graph (Remark 8).
* `Papers.arxiv_2309_00335.xyzChain_unique_isNESS_in_sector`: uniqueness of $\rho^\pm$ in
  $\mathcal{B}_{+,+}$ and $\mathcal{B}_{-,-}$ for the periodic 1D XYZ chain (`sec:XYZ`, Eq. 10).
* `Papers.arxiv_2309_00335.quantumCompass_unique_isNESS_in_sector`: uniqueness of $\rho^\pm$ in
  $\mathcal{B}_{+,+}$ and $\mathcal{B}_{-,-}$ for the 1D quantum compass model (Remark 8, Eq. 16).
* `Papers.arxiv_2309_00335.generalTightBinding_unique_isNESS_in_sector`: uniqueness of the
  NESS in every $U(1)$ particle-number sector $\mathcal{B}_{k,k}$ ($k = 0, \ldots, |V|$) for
  the tight-binding model with bulk dephasing on any connected finite graph (Remark 9).
* `Papers.arxiv_2309_00335.tightBindingChain_unique_isNESS_in_sector`: uniqueness of the NESS
  in every $U(1)$ sector $\mathcal{B}_{k,k}$ ($k = 0, \ldots, N$) for the periodic 1D
  tight-binding chain (`sec:tb`).

## Source correspondence

* Section 4.3 (`sec:XYZ`) and Remark 8 (`eq:xyz_general`): uniqueness of $\rho^\pm$ in
  $\mathcal{B}_{+,+}$ and $\mathcal{B}_{-,-}$.
* Section 4.4 (`sec:tb`) and Remark 9 (`eq:tb_general`): uniqueness of the NESS in every
  $\mathcal{B}_{\alpha,\alpha}$ ($\alpha = 0, \ldots, N$).
* Formalized from `arXiv:2309.00335v1` (`uniqueness_Lindblad.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2309_00335

section ParitySectorUniqueness

/-- For a nonempty finite site set `V`, `1` and `-1` belong to `spectrum ℂ (paritySymmetry V)`. -/
theorem one_and_neg_one_mem_spectrum_paritySymmetry
    (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (1 : ℂ) ∈ spectrum ℂ (paritySymmetry V) ∧ (-1 : ℂ) ∈ spectrum ℂ (paritySymmetry V) := by
  have hplus_ne : parityPlusNESS V ≠ 0 := (isDensityMatrix_parityPlusNESS V).ne_zero
  have hminus_ne : parityMinusNESS V ≠ 0 := (isDensityMatrix_parityMinusNESS V).ne_zero
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    have hmul : ((1 : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) - paritySymmetry V) *
        parityPlusNESS V = 0 := by
      rw [parityPlusNESS_def, Matrix.mul_smul, Matrix.sub_mul, one_smul, Matrix.one_mul,
        Matrix.mul_add, Matrix.mul_one, paritySymmetry_mul_self, add_comm, sub_self, smul_zero]
    exact hplus_ne (hunit.mul_right_eq_zero.mp hmul)
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    have hmul : ((-1 : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) - paritySymmetry V) *
        parityMinusNESS V = 0 := by
      rw [parityMinusNESS_def, Matrix.mul_smul, Matrix.sub_mul, neg_one_smul, neg_one_mul,
        Matrix.mul_sub, Matrix.mul_one, paritySymmetry_mul_self]
      have h0 : (-(1 - paritySymmetry V) - (paritySymmetry V - 1) :
          Matrix (V → Fin 2) (V → Fin 2) ℂ) = 0 := by abel
      rw [h0, smul_zero]
    exact hminus_ne (hunit.mul_right_eq_zero.mp hmul)

/-- Explicit formula for the positive-parity sector projector:
`sectorProjector (paritySymmetry V) 1 = ((1 : ℂ) / 2) • (1 + paritySymmetry V)`. -/
theorem sectorProjector_paritySymmetry_one (V : Type*) [Fintype V] [DecidableEq V] :
    sectorProjector (paritySymmetry V) 1 = ((1 : ℂ) / 2) • (1 + paritySymmetry V) := by
  symm
  refine eq_sectorProjector_of_characterization (paritySymmetry_mem_unitary V) ?_ ?_
  · rw [mem_sectorSubmodule_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, paritySymmetry_mul_self, add_comm,
        one_smul]
    · rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, paritySymmetry_mul_self, add_comm,
        one_smul]
  · intro X hX
    rw [mem_sectorSubmodule_iff, one_smul] at hX
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hX.1, ← two_smul ℂ, smul_smul]
      norm_num
    · rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hX.2, ← two_smul ℂ, smul_smul]
      norm_num

/-- Explicit formula for the negative-parity sector projector:
`sectorProjector (paritySymmetry V) (-1) = ((1 : ℂ) / 2) • (1 - paritySymmetry V)`. -/
theorem sectorProjector_paritySymmetry_neg_one (V : Type*) [Fintype V] [DecidableEq V] :
    sectorProjector (paritySymmetry V) (-1) = ((1 : ℂ) / 2) • (1 - paritySymmetry V) := by
  symm
  refine eq_sectorProjector_of_characterization (paritySymmetry_mem_unitary V) ?_ ?_
  · rw [mem_sectorSubmodule_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, paritySymmetry_mul_self, neg_one_smul]
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
    · rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, paritySymmetry_mul_self, neg_one_smul]
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  · intro X hX
    rw [mem_sectorSubmodule_iff, neg_one_smul] at hX
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hX.1, sub_neg_eq_add, ← two_smul ℂ,
        smul_smul]
      norm_num
    · rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hX.2, sub_neg_eq_add, ← two_smul ℂ,
        smul_smul]
      norm_num

private lemma parityPlusNESS_eq_projector_div_trace
    (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (sectorProjector (paritySymmetry V) 1).trace⁻¹ • sectorProjector (paritySymmetry V) 1 =
      parityPlusNESS V := by
  rw [sectorProjector_paritySymmetry_one]
  have htr : (((1 : ℂ) / 2) • (1 + paritySymmetry V)).trace =
      (2 ^ Fintype.card V : ℂ) / 2 := by
    simp [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_paritySymmetry_eq_zero,
      div_eq_inv_mul]
  rw [htr, parityPlusNESS_def, smul_smul]
  congr 1
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : (2 ^ Fintype.card V : ℂ) ≠ 0 := pow_ne_zero _ h2
  field_simp [h2, hpow]

private lemma parityMinusNESS_eq_projector_div_trace
    (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (sectorProjector (paritySymmetry V) (-1)).trace⁻¹ • sectorProjector (paritySymmetry V) (-1) =
      parityMinusNESS V := by
  rw [sectorProjector_paritySymmetry_neg_one]
  have htr : (((1 : ℂ) / 2) • (1 - paritySymmetry V)).trace =
      (2 ^ Fintype.card V : ℂ) / 2 := by
    simp [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, trace_paritySymmetry_eq_zero,
      div_eq_inv_mul]
  rw [htr, parityMinusNESS_def, smul_smul]
  congr 1
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : (2 ^ Fintype.card V : ℂ) ≠ 0 := pow_ne_zero _ h2
  field_simp [h2, hpow]

/-- **Remark 8 (`eq:xyz_general`)**: For the spin-1/2 XYZ model with bulk dephasing on any
connected finite graph `G = (V, E)` with symmetric zero-diagonal couplings, $|J^x_{j,k}| \neq
|J^y_{j,k}|$ on edges, and $\gamma_j > 0$, $\rho^+ = (\mathbb{I} + S)/2^{|V|}$ and $\rho^- =
(\mathbb{I} - S)/2^{|V|}$ are the unique NESSs in $\mathcal{B}_{+,+}$ and $\mathcal{B}_{-,-}$,
respectively. -/
theorem generalXYZ_unique_isNESS_in_sector {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {Jx Jy Jz : V → V → ℝ}
    (hJx_symm : ∀ j k, Jx j k = Jx k j) (hJy_symm : ∀ j k, Jy j k = Jy k j)
    (hJz_symm : ∀ j k, Jz j k = Jz k j)
    (hJx_diag : ∀ j, Jx j j = 0) (hJy_diag : ∀ j, Jy j j = 0)
    (hJ_adj : ∀ {j k}, G.Adj j k → |Jx j k| ≠ |Jy j k|)
    (hz : V → ℝ) {γ : V → ℝ} (hγ : ∀ j, 0 < γ j) :
    have : Nonempty V := hG.nonempty
    let H := generalXYZHamiltonian Jx Jy Jz hz
    let L := bulkDephasingLindblad γ
    let S := paritySymmetry V
    IsNESS H L (parityPlusNESS V) ∧
      (∀ {ρ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S 1 1 → ρ = parityPlusNESS V) ∧
      IsNESS H L (parityMinusNESS V) ∧
      (∀ {ρ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S (-1) (-1) → ρ = parityMinusNESS V) := by
  have : Nonempty V := hG.nonempty
  dsimp only
  have hS : IsStrongSymmetry (generalXYZHamiltonian Jx Jy Jz hz) (bulkDephasingLindblad γ)
      (paritySymmetry V) :=
    ⟨paritySymmetry_mem_unitary V, commute_paritySymmetry_generalXYZHamiltonian Jx Jy Jz hz,
      commute_paritySymmetry_bulkDephasingLindblad γ⟩
  have hH := generalXYZHamiltonian_isHermitian hJx_symm hJy_symm hJz_symm hz
  have hL := bulkDephasingLindblad_isHermitian γ
  have hgen : Algebra.adjoin ℂ (insert (generalXYZHamiltonian Jx Jy Jz hz)
      (Set.range (bulkDephasingLindblad γ))) = commutantSubalgebra (paritySymmetry V) := by
    apply SetLike.ext'
    exact generalXYZ_adjoin_eq_commutant hG hJx_symm hJy_symm hJx_diag hJy_diag hJ_adj hz hγ
  obtain ⟨h1, hm1⟩ := one_and_neg_one_mem_spectrum_paritySymmetry V
  obtain ⟨_, hness1, _, huniq1⟩ :=
    unique_isNESS_in_sector_eq_projector_div_dim hS hH hL hgen h1
  obtain ⟨_, hnessm1, _, huniqm1⟩ :=
    unique_isNESS_in_sector_eq_projector_div_dim hS hH hL hgen hm1
  rw [parityPlusNESS_eq_projector_div_trace V] at hness1 huniq1
  rw [parityMinusNESS_eq_projector_div_trace V] at hnessm1 huniqm1
  exact ⟨hness1, huniq1, hnessm1, huniqm1⟩

/-- **Subsection 4.3 (`sec:XYZ`, Eq. 10)**: For the periodic 1D XYZ chain with $N \ge 2$,
$|J_x| \neq |J_y|$, and bulk dephasing rate $\gamma > 0$, $\rho^+ = (\mathbb{I}_{2^N} + S)/2^N$
and $\rho^- = (\mathbb{I}_{2^N} - S)/2^N$ are the unique NESSs in $\mathcal{B}_{+,+}$ and
$\mathcal{B}_{-,-}$, respectively. -/
theorem xyzChain_unique_isNESS_in_sector {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Jx Jy : ℝ} (hJ : |Jx| ≠ |Jy|) (Jz hz : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    let H := xyzChainHamiltonian N Jx Jy Jz hz
    let L := bulkDephasingLindblad (fun _ : Fin N ↦ γ)
    let S := paritySymmetry (Fin N)
    IsNESS H L (parityPlusNESS (Fin N)) ∧
      (∀ {ρ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S 1 1 → ρ = parityPlusNESS (Fin N)) ∧
      IsNESS H L (parityMinusNESS (Fin N)) ∧
      (∀ {ρ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S (-1) (-1) → ρ = parityMinusNESS (Fin N)) := by
  dsimp only
  have hS : IsStrongSymmetry (xyzChainHamiltonian N Jx Jy Jz hz)
      (bulkDephasingLindblad (fun _ : Fin N ↦ γ)) (paritySymmetry (Fin N)) :=
    ⟨paritySymmetry_mem_unitary (Fin N), commute_paritySymmetry_xyzChainHamiltonian hN Jx Jy Jz hz,
      commute_paritySymmetry_bulkDephasingLindblad _⟩
  have hH := xyzChainHamiltonian_isHermitian N Jx Jy Jz hz
  have hL := bulkDephasingLindblad_isHermitian (fun _ : Fin N ↦ γ)
  have hgen : Algebra.adjoin ℂ (insert (xyzChainHamiltonian N Jx Jy Jz hz)
      (Set.range (bulkDephasingLindblad (fun _ : Fin N ↦ γ)))) =
      commutantSubalgebra (paritySymmetry (Fin N)) := by
    apply SetLike.ext'
    exact xyzChain_adjoin_eq_commutant hN hJ Jz hz hγ
  obtain ⟨h1, hm1⟩ := one_and_neg_one_mem_spectrum_paritySymmetry (Fin N)
  obtain ⟨_, hness1, _, huniq1⟩ :=
    unique_isNESS_in_sector_eq_projector_div_dim hS hH hL hgen h1
  obtain ⟨_, hnessm1, _, huniqm1⟩ :=
    unique_isNESS_in_sector_eq_projector_div_dim hS hH hL hgen hm1
  rw [parityPlusNESS_eq_projector_div_trace (Fin N)] at hness1 huniq1
  rw [parityMinusNESS_eq_projector_div_trace (Fin N)] at hnessm1 huniqm1
  exact ⟨hness1, huniq1, hnessm1, huniqm1⟩

/-- **Remark 8 (Eq. 16)**: For the 1D quantum compass model on $2m$ sites ($m \ge 1$) with
$J_x \neq 0$, $J_y \neq 0$, and bulk dephasing rate $\gamma > 0$, $\rho^+$ and $\rho^-$ are the
unique NESSs in $\mathcal{B}_{+,+}$ and $\mathcal{B}_{-,-}$, respectively. -/
theorem quantumCompass_unique_isNESS_in_sector {m : ℕ} (hm : 1 ≤ m)
    {Jx Jy : ℝ} (hJx : Jx ≠ 0) (hJy : Jy ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    have : NeZero (2 * m) := ⟨by omega⟩
    let H := quantumCompassHamiltonian m Jx Jy
    let L := bulkDephasingLindblad (fun _ : Fin (2 * m) ↦ γ)
    let S := paritySymmetry (Fin (2 * m))
    IsNESS H L (parityPlusNESS (Fin (2 * m))) ∧
      (∀ {ρ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S 1 1 → ρ = parityPlusNESS (Fin (2 * m))) ∧
      IsNESS H L (parityMinusNESS (Fin (2 * m))) ∧
      (∀ {ρ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S (-1) (-1) →
        ρ = parityMinusNESS (Fin (2 * m))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  dsimp only
  have hS : IsStrongSymmetry (quantumCompassHamiltonian m Jx Jy)
      (bulkDephasingLindblad (fun _ : Fin (2 * m) ↦ γ)) (paritySymmetry (Fin (2 * m))) :=
    ⟨paritySymmetry_mem_unitary (Fin (2 * m)),
      commute_paritySymmetry_quantumCompassHamiltonian m Jx Jy,
      commute_paritySymmetry_bulkDephasingLindblad _⟩
  have hH := quantumCompassHamiltonian_isHermitian m Jx Jy
  have hL := bulkDephasingLindblad_isHermitian (fun _ : Fin (2 * m) ↦ γ)
  have hgen : Algebra.adjoin ℂ (insert (quantumCompassHamiltonian m Jx Jy)
      (Set.range (bulkDephasingLindblad (fun _ : Fin (2 * m) ↦ γ)))) =
      commutantSubalgebra (paritySymmetry (Fin (2 * m))) := by
    apply SetLike.ext'
    exact quantumCompass_adjoin_eq_commutant hm hJx hJy hγ
  obtain ⟨h1, hm1⟩ := one_and_neg_one_mem_spectrum_paritySymmetry (Fin (2 * m))
  obtain ⟨_, hness1, _, huniq1⟩ :=
    unique_isNESS_in_sector_eq_projector_div_dim hS hH hL hgen h1
  obtain ⟨_, hnessm1, _, huniqm1⟩ :=
    unique_isNESS_in_sector_eq_projector_div_dim hS hH hL hgen hm1
  rw [parityPlusNESS_eq_projector_div_trace (Fin (2 * m))] at hness1 huniq1
  rw [parityMinusNESS_eq_projector_div_trace (Fin (2 * m))] at hnessm1 huniqm1
  exact ⟨hness1, huniq1, hnessm1, huniqm1⟩

end ParitySectorUniqueness

section TightBindingSectorUniqueness

/-- Every `k ≤ Fintype.card V` yields an eigenvalue `Complex.exp (Complex.I * (k : ℂ))` in
`spectrum ℂ (u1ParticleSymmetry V)`. -/
theorem exp_I_mem_spectrum_u1ParticleSymmetry (V : Type*) [Fintype V] [DecidableEq V]
    [LinearOrder V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    Complex.exp (Complex.I * (k : ℂ)) ∈ spectrum ℂ (u1ParticleSymmetry V) := by
  obtain ⟨S, _, hS_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa using hk)
  let s₀ : V → Fin 2 := fun j ↦ if j ∈ S then 0 else 1
  have hcnt : (Finset.univ.filter fun j ↦ s₀ j = 0).card = k := by
    have hfilt : (Finset.univ.filter fun j ↦ s₀ j = 0) = S := by
      ext j
      simp [s₀]
    rw [hfilt, hS_card]
  have heig : u1ParticleSymmetry V *ᵥ (Pi.single s₀ 1 : (V → Fin 2) → ℂ) =
      Complex.exp (Complex.I * (k : ℂ)) • (Pi.single s₀ 1 : (V → Fin 2) → ℂ) := by
    ext s
    rw [u1ParticleSymmetry_diagonal, Matrix.mulVec_diagonal]
    simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hs
    · subst hs; rw [hcnt, mul_one]
    · simp
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  have hker : (Complex.exp (Complex.I * (k : ℂ)) •
      (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) - u1ParticleSymmetry V) *ᵥ
      (Pi.single s₀ 1 : (V → Fin 2) → ℂ) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  obtain ⟨u, hu⟩ := hunit
  have hzero : (Pi.single s₀ 1 : (V → Fin 2) → ℂ) = 0 := by
    calc
      (Pi.single s₀ 1 : (V → Fin 2) → ℂ) = ((↑u⁻¹ * ↑u : Matrix (V → Fin 2) (V → Fin 2) ℂ)) *ᵥ
          (Pi.single s₀ 1 : (V → Fin 2) → ℂ) := by
        rw [Units.inv_mul, Matrix.one_mulVec]
      _ = (↑u⁻¹ : Matrix (V → Fin 2) (V → Fin 2) ℂ) *ᵥ
          ((↑u : Matrix (V → Fin 2) (V → Fin 2) ℂ) *ᵥ (Pi.single s₀ 1 : (V → Fin 2) → ℂ)) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hu, hker, Matrix.mulVec_zero]
  have hev := congr_fun hzero s₀
  simp at hev

/-- **Remark 9 (`eq:tb_general`)**: For the fermionic tight-binding model with bulk dephasing on
any connected finite ordered graph `G = (V, E)` with Hermitian hopping $t_{j,k} = t_{k,j}^*$,
$t_{j,k} \neq 0$ on edges, and $\gamma_j > 0$, for every particle-number sector $k \in
\{0, 1, \ldots, |V|\}$, the normalized sector projector $(P_k.\mathrm{trace})^{-1} P_k$ is the
unique NESS in $\mathcal{B}_{k,k}$. -/
theorem generalTightBinding_unique_isNESS_in_sector {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected) {t : V → V → ℂ}
    (ht_herm : ∀ j k, t j k = star (t k j)) (ht_adj : ∀ j k, G.Adj j k → t j k ≠ 0)
    (δ : ℝ) {γ : V → ℝ} (hγ : ∀ j, 0 < γ j) (k : Fin (Fintype.card V + 1)) :
    let H := generalTightBindingHamiltonian t δ
    let L := dephasingFermionLindblad γ
    let S := u1ParticleSymmetry V
    let α := Complex.exp (Complex.I * (k.1 : ℂ))
    let P := sectorProjector S α
    0 < P.trace.re ∧
      IsNESS H L (P.trace⁻¹ • P) ∧
      P.trace⁻¹ • P ∈ sectorSubmodule S α α ∧
      ∀ {ρ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S α α → ρ = P.trace⁻¹ • P := by
  dsimp only
  have hS : IsStrongSymmetry (generalTightBindingHamiltonian t δ) (dephasingFermionLindblad γ)
      (u1ParticleSymmetry V) :=
    generalTightBinding_isStrongSymmetry t δ γ
  have hH := generalTightBindingHamiltonian_isHermitian ht_herm δ
  have hL := dephasingFermionLindblad_isHermitian γ
  have hgen : Algebra.adjoin ℂ (insert (generalTightBindingHamiltonian t δ)
      (Set.range (dephasingFermionLindblad γ))) = commutantSubalgebra (u1ParticleSymmetry V) := by
    apply SetLike.ext'
    exact generalTightBinding_adjoin_eq_commutant hG ht_herm ht_adj δ hγ
  have hα := exp_I_mem_spectrum_u1ParticleSymmetry V (Nat.lt_succ_iff.mp k.2)
  exact unique_isNESS_in_sector_eq_projector_div_dim hS hH hL hgen hα

/-- **Subsection 4.4 (`sec:tb`)**: For the periodic 1D tight-binding chain of length $N \ge 1$
with nonzero hopping $t \neq 0$, real chemical-potential shift $\delta$, and bulk dephasing rate
$\gamma > 0$, for every particle-number sector $k \in \{0, 1, \ldots, N\}$, the normalized sector
projector $(P_k.\mathrm{trace})^{-1} P_k$ is the unique NESS in $\mathcal{B}_{k,k}$. -/
theorem tightBindingChain_unique_isNESS_in_sector (N : ℕ) [NeZero N] {t : ℝ} (ht : t ≠ 0)
    (δ : ℝ) {γ : ℝ} (hγ : 0 < γ) (k : Fin (N + 1)) :
    let H := tightBindingChainHamiltonian N t δ
    let L := dephasingFermionLindblad (fun _ : Fin N ↦ γ)
    let S := u1ParticleSymmetry (Fin N)
    let α := Complex.exp (Complex.I * (k.1 : ℂ))
    let P := sectorProjector S α
    0 < P.trace.re ∧
      IsNESS H L (P.trace⁻¹ • P) ∧
      P.trace⁻¹ • P ∈ sectorSubmodule S α α ∧
      ∀ {ρ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S α α → ρ = P.trace⁻¹ • P := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  dsimp only
  have hS : IsStrongSymmetry (tightBindingChainHamiltonian N t δ)
      (dephasingFermionLindblad (fun _ : Fin N ↦ γ)) (u1ParticleSymmetry (Fin N)) :=
    ⟨u1ParticleSymmetry_mem_unitary (Fin N),
      commute_u1ParticleSymmetry_tightBindingChainHamiltonian N t δ,
      fun j ↦ (commute_u1ParticleSymmetry_fermionNumber j).smul_right _⟩
  have hH := tightBindingChainHamiltonian_isHermitian N t δ
  have hL := dephasingFermionLindblad_isHermitian (fun _ : Fin N ↦ γ)
  have hgen : Algebra.adjoin ℂ (insert (tightBindingChainHamiltonian N t δ)
      (Set.range (dephasingFermionLindblad (fun _ : Fin N ↦ γ)))) =
      commutantSubalgebra (u1ParticleSymmetry (Fin N)) := by
    apply SetLike.ext'
    exact tightBindingChain_adjoin_eq_commutant N ht δ hγ
  have hk' : k.1 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_iff.mp k.2
  have hα := exp_I_mem_spectrum_u1ParticleSymmetry (Fin N) hk'
  exact unique_isNESS_in_sector_eq_projector_div_dim hS hH hL hgen hα

end TightBindingSectorUniqueness

end Papers.arxiv_2309_00335
