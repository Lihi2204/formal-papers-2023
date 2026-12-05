module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v1), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.Hamiltonians
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Total-Spin Sectors, Rayleigh–Ritz Variational Theory, and Singlet Expectations

This module formalizes total-spin sectors, highest-weight subspaces, Rayleigh–Ritz minimum
energies, highest-weight reduction, exact ferromagnetic vacuum energies, the singlet FOEL-violation
conjecture, and $\mathrm{SU}(2)$ singlet expectation identities from Sections 1–2 of Heson, Starr,
and Thornton (`arXiv:2307.12773v1`).

## Main declarations

* `Papers.arxiv_2307_12773.spinSectorHalf`, `Papers.arxiv_2307_12773.spinSector`,
  `Papers.arxiv_2307_12773.highestWeightSector`: total-spin and highest-weight subspaces.
* `Papers.arxiv_2307_12773.rayleighQuotient`, `Papers.arxiv_2307_12773.minEnergy`,
  `Papers.arxiv_2307_12773.ringMinEnergy`, `Papers.arxiv_2307_12773.openChainMinEnergy`,
  `Papers.arxiv_2307_12773.graphMinEnergy`: Rayleigh quotient and sector minimum energies.
* `Papers.arxiv_2307_12773.exists_minEnergy_eigenvector`,
  `Papers.arxiv_2307_12773.isEigenvalue_of_rayleighQuotient_eq_minEnergy`,
  `Papers.arxiv_2307_12773.minEnergy_spinSectorHalf_eq_highestWeightSector`: finite-dimensional
  Rayleigh–Ritz theory and highest-weight spectral reduction.
* `Papers.arxiv_2307_12773.ringMinEnergy_top_eq_zero`,
  `Papers.arxiv_2307_12773.openChainMinEnergy_top_eq_zero`: ferromagnetic vacuum energy.
* `Papers.arxiv_2307_12773.SingletFOELViolationConjecture`,
  `Papers.arxiv_2307_12773.SatisfiesFOEL`, `Papers.arxiv_2307_12773.singlet_sum_spinZ_ring`.

## Source correspondence

* Section 1 (`eq:EminDef`, lines 202–216): $\mathcal{H}_{\mathrm{tot}}(S)$ and
  $E_{\min}^{\mathrm{FM}}(S; T_L)$.
* Section 2 (lines 338–388, 789–799): Rayleigh–Ritz characterization, singlet FOEL-violation
  conjecture, open-chain/graph minimum energies, FOEL-$n$ predicate, and singlet expectations.

## Formalization Notes

In Section 2 (lines 386–387), the FOEL-$n$ inequality is printed with `<` instead of `>` for
$L/2 - n$ versus $L/2 - n + 1$; `SatisfiesFOEL` uses the ferromagnetic ordering
$E_{\min}^{\mathrm{FM}}(L/2 - n + 1; \mathcal{G}) < E_{\min}^{\mathrm{FM}}(L/2 - n; \mathcal{G})$.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2307_12773

/-! ### Total-spin and highest-weight subspaces -/

section Sectors

/-- Total-spin Casimir eigenspace for half-integer spin $S = k/2$. -/
noncomputable def spinSectorHalf (L k : ℕ) : Submodule ℂ (QubitSpace L) :=
  LinearMap.ker (casimirOp L - (((k : ℂ) / 2) * ((k : ℂ) / 2 + 1)) • LinearMap.id)

/-- Total-spin Casimir eigenspace $\mathcal{H}_{\mathrm{tot}}(S)$ for integer spin $S$. -/
noncomputable def spinSector (L S : ℕ) : Submodule ℂ (QubitSpace L) :=
  LinearMap.ker (casimirOp L - ((S : ℂ) * ((S : ℂ) + 1)) • LinearMap.id)

/-- Highest-weight subspace $\ker(S^+_{\mathrm{tot}}) \cap \ker(S^{(3)}_{\mathrm{tot}} -
\frac{k}{2}\mathbbm{1})$ for spin $S = k/2$. -/
noncomputable def highestWeightSector (L k : ℕ) : Submodule ℂ (QubitSpace L) :=
  LinearMap.ker (totalSpinPlus L) ⊓ LinearMap.ker (totalSpinZ L - ((k : ℂ) / 2) • LinearMap.id)

/-- Identification of `spinSector L S` with `spinSectorHalf L (2 * S)`. -/
lemma spinSector_eq_spinSectorHalf (L S : ℕ) : spinSector L S = spinSectorHalf L (2 * S) := by
  simp [spinSector, spinSectorHalf]

/-- Membership characterization for `spinSectorHalf L k`. -/
lemma mem_spinSectorHalf_iff {L k : ℕ} {ψ : QubitSpace L} :
    ψ ∈ spinSectorHalf L k ↔ casimirOp L ψ = (((k : ℂ) / 2) * ((k : ℂ) / 2 + 1)) • ψ := by
  simp [spinSectorHalf, LinearMap.mem_ker, sub_eq_zero]

/-- Membership characterization for `spinSector L S`. -/
lemma mem_spinSector_iff {L S : ℕ} {ψ : QubitSpace L} :
    ψ ∈ spinSector L S ↔ casimirOp L ψ = ((S : ℂ) * ((S : ℂ) + 1)) • ψ := by
  simp [spinSector, LinearMap.mem_ker, sub_eq_zero]

/-- Membership characterization for `highestWeightSector L k`. -/
lemma mem_highestWeightSector_iff {L k : ℕ} {ψ : QubitSpace L} :
    ψ ∈ highestWeightSector L k ↔
      totalSpinPlus L ψ = 0 ∧ totalSpinZ L ψ = ((k : ℂ) / 2) • ψ := by
  simp [highestWeightSector, Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]

/-- Every highest-weight vector of weight $k/2$ lies in `spinSectorHalf L k`. -/
lemma highestWeightSector_le_spinSectorHalf (L k : ℕ) :
    highestWeightSector L k ≤ spinSectorHalf L k := by
  intro ψ hψ
  rw [mem_highestWeightSector_iff] at hψ
  rw [mem_spinSectorHalf_iff, casimirOp_eq_z_sq_add_z_add_minus_plus]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hψ.1, hψ.2, map_smul, map_zero, add_zero,
    smul_smul, ← add_smul]
  congr 1; ring

/-- Singlet sector membership: `ψ ∈ spinSector L 0 ↔ casimirOp L ψ = 0`. -/
lemma mem_spinSector_zero_iff {L : ℕ} {ψ : QubitSpace L} :
    ψ ∈ spinSector L 0 ↔ casimirOp L ψ = 0 := by
  simp [mem_spinSector_iff]

private lemma re_inner_self_eq_norm_sq {L : ℕ} (v : QubitSpace L) :
    (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  have h : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- Casimir quadratic-form identity:
$\mathrm{Re}\langle\psi, \mathcal{C}_{\mathrm{tot}}\psi\rangle =
\|S^{(1)}_{\mathrm{tot}}\psi\|^2 + \|S^{(2)}_{\mathrm{tot}}\psi\|^2 +
\|S^{(3)}_{\mathrm{tot}}\psi\|^2$. -/
lemma re_inner_casimirOp_eq (L : ℕ) (ψ : QubitSpace L) :
    (⟪ψ, casimirOp L ψ⟫_ℂ).re =
      ‖totalSpinX L ψ‖ ^ 2 + ‖totalSpinY L ψ‖ ^ 2 + ‖totalSpinZ L ψ‖ ^ 2 := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_right, Complex.add_re]
  rw [← isSymmetric_totalSpinX L ψ _, ← isSymmetric_totalSpinY L ψ _,
    ← isSymmetric_totalSpinZ L ψ _, re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq,
    re_inner_self_eq_norm_sq]

/-- Singlet characterization by vanishing of $S^{(1)}_{\mathrm{tot}}, S^{(2)}_{\mathrm{tot}},
S^{(3)}_{\mathrm{tot}}$. -/
lemma mem_spinSector_zero_iff_totalSpin_eq_zero {L : ℕ} {ψ : QubitSpace L} :
    ψ ∈ spinSector L 0 ↔
      totalSpinX L ψ = 0 ∧ totalSpinY L ψ = 0 ∧ totalSpinZ L ψ = 0 := by
  rw [mem_spinSector_zero_iff]
  constructor
  · intro h
    have hre := re_inner_casimirOp_eq L ψ
    rw [h, inner_zero_right, Complex.zero_re] at hre
    have h0 := sq_nonneg ‖totalSpinX L ψ‖
    have h1 := sq_nonneg ‖totalSpinY L ψ‖
    have h2 := sq_nonneg ‖totalSpinZ L ψ‖
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  · rintro ⟨hx, hy, hz⟩; rw [casimirOp_def]; simp [hx, hy, hz]

/-- Singlet characterization by vanishing of $S^+_{\mathrm{tot}}$ and $S^{(3)}_{\mathrm{tot}}$. -/
lemma mem_spinSector_zero_iff_plus_and_z {L : ℕ} {ψ : QubitSpace L} :
    ψ ∈ spinSector L 0 ↔ totalSpinPlus L ψ = 0 ∧ totalSpinZ L ψ = 0 := by
  constructor
  · intro h
    obtain ⟨hx, hy, hz⟩ := mem_spinSector_zero_iff_totalSpin_eq_zero.mp h
    exact ⟨by rw [totalSpinPlus_eq]; simp [hx, hy], hz⟩
  · rintro ⟨hp, hz⟩
    rw [mem_spinSector_zero_iff, casimirOp_eq_z_sq_add_z_add_minus_plus]; simp [hp, hz]

/-- The spin-$0$ highest-weight sector coincides with `spinSector L 0`. -/
lemma highestWeightSector_zero_eq_spinSector_zero (L : ℕ) :
    highestWeightSector L 0 = spinSector L 0 := by
  ext ψ; simp [mem_highestWeightSector_iff, mem_spinSector_zero_iff_plus_and_z]

end Sectors

/-! ### Rayleigh quotient and minimum sector energies -/

section Rayleigh

/-- Real Rayleigh quotient $\mathrm{Re}\langle\psi, H\psi\rangle / \|\psi\|^2$. -/
noncomputable def rayleighQuotient {L : ℕ} (H : QubitSpace L →ₗ[ℂ] QubitSpace L)
    (ψ : QubitSpace L) : ℝ :=
  (⟪ψ, H ψ⟫_ℂ).re / ‖ψ‖ ^ 2

/-- Definitional unfolding of `rayleighQuotient`. -/
lemma rayleighQuotient_def {L : ℕ} (H : QubitSpace L →ₗ[ℂ] QubitSpace L) (ψ : QubitSpace L) :
    rayleighQuotient H ψ = (⟪ψ, H ψ⟫_ℂ).re / ‖ψ‖ ^ 2 := by rfl

/-- Scale invariance of `rayleighQuotient` under nonzero complex scalar multiplication. -/
lemma rayleighQuotient_smul {L : ℕ} (H : QubitSpace L →ₗ[ℂ] QubitSpace L) {c : ℂ} (hc : c ≠ 0)
    (ψ : QubitSpace L) : rayleighQuotient H (c • ψ) = rayleighQuotient H ψ := by
  rw [rayleighQuotient_def, rayleighQuotient_def, map_smul, inner_smul_left, inner_smul_right,
    norm_smul, mul_pow]
  have hmul : (starRingEnd ℂ) c * (c * ⟪ψ, H ψ⟫_ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪ψ, H ψ⟫_ℂ := by
    rw [← mul_assoc, Complex.conj_mul']; push_cast; rfl
  rw [hmul, Complex.re_ofReal_mul]
  exact mul_div_mul_left _ _ (by positivity)

/-- The Rayleigh quotient of a nonzero real-eigenvalue eigenvector equals its eigenvalue. -/
lemma rayleighQuotient_eq_of_eigenvector {L : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {ψ : QubitSpace L} {E : ℝ} (hψ : ψ ≠ 0) (heig : H ψ = (E : ℂ) • ψ) :
    rayleighQuotient H ψ = E := by
  rw [rayleighQuotient_def, heig, inner_smul_right, Complex.re_ofReal_mul, re_inner_self_eq_norm_sq]
  exact mul_div_cancel_right₀ E (by positivity)

/-- Variational minimum energy of $H$ on a subspace $W$ (Equation `eq:EminDef`). -/
noncomputable def minEnergy {L : ℕ} (H : QubitSpace L →ₗ[ℂ] QubitSpace L)
    (W : Submodule ℂ (QubitSpace L)) : ℝ :=
  sInf {r : ℝ | ∃ ψ ∈ W, ψ ≠ 0 ∧ r = rayleighQuotient H ψ}

/-- Definitional unfolding of `minEnergy`. -/
lemma minEnergy_def {L : ℕ} (H : QubitSpace L →ₗ[ℂ] QubitSpace L)
    (W : Submodule ℂ (QubitSpace L)) :
    minEnergy H W = sInf {r : ℝ | ∃ ψ ∈ W, ψ ≠ 0 ∧ r = rayleighQuotient H ψ} := by rfl

/-- Minimum energy $E_{\min}^{\mathrm{FM}}(S; T_L)$ of the spin-ring Hamiltonian. -/
noncomputable def ringMinEnergy (L S : ℕ) : ℝ :=
  minEnergy (ringHamiltonian L) (spinSector L S)

/-- Minimum energy $E_{\min}^{\mathrm{FM}}(S; C_L)$ of the open-chain Hamiltonian. -/
noncomputable def openChainMinEnergy (L S : ℕ) : ℝ :=
  minEnergy (openChainHamiltonian L) (spinSector L S)

/-- Minimum energy $E_{\min}^{\mathrm{FM}}(S; \mathcal{G})$ of the graph Heisenberg Hamiltonian. -/
noncomputable def graphMinEnergy {L : ℕ} (G : SimpleGraph (Fin L)) [DecidableRel G.Adj]
    (S : ℕ) : ℝ :=
  minEnergy (graphHamiltonian G) (spinSector L S)

/-- Definitional unfolding of `ringMinEnergy`. -/
lemma ringMinEnergy_def (L S : ℕ) :
    ringMinEnergy L S = minEnergy (ringHamiltonian L) (spinSector L S) := by rfl

/-- Definitional unfolding of `openChainMinEnergy`. -/
lemma openChainMinEnergy_def (L S : ℕ) :
    openChainMinEnergy L S = minEnergy (openChainHamiltonian L) (spinSector L S) := by rfl

/-- Definitional unfolding of `graphMinEnergy`. -/
lemma graphMinEnergy_def {L : ℕ} (G : SimpleGraph (Fin L)) [DecidableRel G.Adj] (S : ℕ) :
    graphMinEnergy G S = minEnergy (graphHamiltonian G) (spinSector L S) := by rfl

end Rayleigh

/-! ### Finite-dimensional Rayleigh–Ritz theorem and invariant subspaces -/

section RayleighRitz

private lemma spectral_gap_eq {L n : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {W : Submodule ℂ (QubitSpace L)} (hH : H.IsSymmetric) (hW : ∀ ψ ∈ W, H ψ ∈ W)
    (hn : Module.finrank ℂ W = n) (hpos : 0 < n) (w : W) :
    let hHW := hH.restrict_invariant hW
    let b := hHW.eigenvectorBasis hn
    let ev := hHW.eigenvalues hn
    let i₀ : Fin n := ⟨n - 1, by omega⟩
    (⟪(w : QubitSpace L), H w⟫_ℂ).re - ev i₀ * ‖(w : QubitSpace L)‖ ^ 2 =
      ∑ i : Fin n, (ev i - ev i₀) * ‖b.repr w i‖ ^ 2 ∧
      ∀ i : Fin n, 0 ≤ (ev i - ev i₀) * ‖b.repr w i‖ ^ 2 := by
  intro hHW b ev i₀
  have hinner : (⟪(w : QubitSpace L), H w⟫_ℂ).re = ∑ i : Fin n, ev i * ‖b.repr w i‖ ^ 2 := by
    have h1 : ⟪(w : QubitSpace L), H w⟫_ℂ = ⟪b.repr w, b.repr (H.restrict hW w)⟫_ℂ :=
      (b.repr.inner_map_map w (H.restrict hW w)).symm
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((b.repr (H.restrict hW w) i) * (starRingEnd ℂ) (b.repr w i)).re = _
    have hrepr : b.repr (H.restrict hW w) i = (ev i : ℂ) * b.repr w i :=
      hHW.eigenvectorBasis_apply_self_apply hn w i
    rw [hrepr]
    have hmul : ((ev i : ℂ) * b.repr w i) * (starRingEnd ℂ) (b.repr w i) =
        ((ev i * ‖b.repr w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj']; push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have hnorm : ‖(w : QubitSpace L)‖ ^ 2 = ∑ i : Fin n, ‖b.repr w i‖ ^ 2 := by
    change ‖w‖ ^ 2 = _
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq]
  refine ⟨?_, fun i ↦ mul_nonneg ?_ (sq_nonneg _)⟩
  · rw [hinner, hnorm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · have hi : i ≤ i₀ := Nat.le_sub_one_of_lt i.2
    linarith [hHW.eigenvalues_antitone hn hi]

private lemma minEnergy_eq_last_eigenvalue {L n : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {W : Submodule ℂ (QubitSpace L)} (hH : H.IsSymmetric) (hW : ∀ ψ ∈ W, H ψ ∈ W)
    (hn : Module.finrank ℂ W = n) (hpos : 0 < n) :
    minEnergy H W = (hH.restrict_invariant hW).eigenvalues hn ⟨n - 1, by omega⟩ := by
  let hHW := hH.restrict_invariant hW
  let b := hHW.eigenvectorBasis hn
  let ev := hHW.eigenvalues hn
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hle : ∀ ψ ∈ W, ψ ≠ 0 → ev i₀ ≤ rayleighQuotient H ψ := by
    intro ψ hψW hψne
    obtain ⟨hdiff, hnn⟩ := spectral_gap_eq hH hW hn hpos ⟨ψ, hψW⟩
    rw [rayleighQuotient_def, le_div_iff₀ (by positivity)]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnn i]
  have hψ₀_norm : ‖(b i₀ : QubitSpace L)‖ = 1 := b.orthonormal.1 i₀
  have hψ₀_ne : (b i₀ : QubitSpace L) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hψ₀_norm; norm_num at hψ₀_norm
  have hψ₀_rq : rayleighQuotient H (b i₀ : QubitSpace L) = ev i₀ :=
    rayleighQuotient_eq_of_eigenvector hψ₀_ne
      (congrArg Subtype.val (hHW.apply_eigenvectorBasis hn i₀))
  rw [minEnergy_def]
  have hne : {r : ℝ | ∃ ψ ∈ W, ψ ≠ 0 ∧ r = rayleighQuotient H ψ}.Nonempty :=
    ⟨ev i₀, (b i₀ : QubitSpace L), (b i₀).2, hψ₀_ne, hψ₀_rq.symm⟩
  have hbdd : BddBelow {r : ℝ | ∃ ψ ∈ W, ψ ≠ 0 ∧ r = rayleighQuotient H ψ} :=
    ⟨ev i₀, by rintro _ ⟨ψ, hψW, hψne, rfl⟩; exact hle ψ hψW hψne⟩
  refine le_antisymm (csInf_le hbdd ⟨(b i₀ : QubitSpace L), (b i₀).2, hψ₀_ne, hψ₀_rq.symm⟩)
    (le_csInf hne ?_)
  rintro _ ⟨ψ, hψW, hψne, rfl⟩
  exact hle ψ hψW hψne

/-- Variational lower bound: `minEnergy H W ≤ rayleighQuotient H ψ` for any nonzero `ψ ∈ W`
when `H` is symmetric and preserves `W`. -/
lemma minEnergy_le_rayleighQuotient {L : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {W : Submodule ℂ (QubitSpace L)} (hH : H.IsSymmetric) (hW : ∀ ψ ∈ W, H ψ ∈ W)
    {ψ : QubitSpace L} (hψW : ψ ∈ W) (hψ : ψ ≠ 0) :
    minEnergy H W ≤ rayleighQuotient H ψ := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
    (fun hbot ↦ hψ (by simpa [hbot] using hψW))
  have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos
  rw [minEnergy_eq_last_eigenvalue hH hW rfl hpos, rayleighQuotient_def,
    le_div_iff₀ (by positivity)]
  obtain ⟨hdiff, hnn⟩ := spectral_gap_eq hH hW rfl hpos ⟨ψ, hψW⟩
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hnn i]

/-- Finite-dimensional Rayleigh–Ritz attainment: every symmetric operator `H` preserving a
nontrivial subspace `W` has a unit eigenvector in `W` with eigenvalue `minEnergy H W`. -/
theorem exists_minEnergy_eigenvector {L : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {W : Submodule ℂ (QubitSpace L)} (hH : H.IsSymmetric) (hW : ∀ ψ ∈ W, H ψ ∈ W)
    (hWne : W ≠ ⊥) : ∃ ψ ∈ W, ‖ψ‖ = 1 ∧ H ψ = (minEnergy H W : ℂ) • ψ := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
  have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos
  let hHW := hH.restrict_invariant hW
  let i₀ : Fin (Module.finrank ℂ W) := ⟨Module.finrank ℂ W - 1, by omega⟩
  refine ⟨(hHW.eigenvectorBasis rfl i₀ : QubitSpace L), (hHW.eigenvectorBasis rfl i₀).2,
    (hHW.eigenvectorBasis rfl).orthonormal.1 i₀, ?_⟩
  rw [minEnergy_eq_last_eigenvalue hH hW rfl hpos]
  exact congrArg Subtype.val (hHW.apply_eigenvectorBasis rfl i₀)

/-- Every real eigenvalue realized in an invariant subspace `W` bounds `minEnergy H W` above. -/
lemma minEnergy_le_of_eigenvector {L : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {W : Submodule ℂ (QubitSpace L)} (hH : H.IsSymmetric) (hW : ∀ ψ ∈ W, H ψ ∈ W)
    {ψ : QubitSpace L} {E : ℝ} (hψW : ψ ∈ W) (hψ : ψ ≠ 0) (heig : H ψ = (E : ℂ) • ψ) :
    minEnergy H W ≤ E := by
  rw [← rayleighQuotient_eq_of_eigenvector hψ heig]
  exact minEnergy_le_rayleighQuotient hH hW hψW hψ

/-- Characterization of `minEnergy H W` by a uniform Rayleigh-quotient lower bound and an
attaining nonzero trial vector in `W`. -/
lemma eq_minEnergy_of_le_rayleighQuotient {L : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {W : Submodule ℂ (QubitSpace L)} {E : ℝ} {ψ₀ : QubitSpace L}
    (hψ₀W : ψ₀ ∈ W) (hψ₀ : ψ₀ ≠ 0) (hψ₀E : rayleighQuotient H ψ₀ ≤ E)
    (hle : ∀ ψ ∈ W, ψ ≠ 0 → E ≤ rayleighQuotient H ψ) :
    minEnergy H W = E := by
  rw [minEnergy_def]
  have hne : {r : ℝ | ∃ ψ ∈ W, ψ ≠ 0 ∧ r = rayleighQuotient H ψ}.Nonempty :=
    ⟨rayleighQuotient H ψ₀, ψ₀, hψ₀W, hψ₀, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ ψ ∈ W, ψ ≠ 0 ∧ r = rayleighQuotient H ψ} :=
    ⟨E, by rintro _ ⟨ψ, hψW, hψ, rfl⟩; exact hle ψ hψW hψ⟩
  refine le_antisymm (le_trans (csInf_le hbdd ⟨ψ₀, hψ₀W, hψ₀, rfl⟩) hψ₀E) (le_csInf hne ?_)
  rintro _ ⟨ψ, hψW, hψ, rfl⟩
  exact hle ψ hψW hψ

/-- Rayleigh–Ritz criticality: any nonzero vector in an invariant subspace `W` achieving
`rayleighQuotient H ψ = minEnergy H W` is an eigenvector of `H` with eigenvalue
`minEnergy H W`. -/
theorem isEigenvalue_of_rayleighQuotient_eq_minEnergy {L : ℕ}
    {H : QubitSpace L →ₗ[ℂ] QubitSpace L} {W : Submodule ℂ (QubitSpace L)}
    (hH : H.IsSymmetric) (hW : ∀ ψ ∈ W, H ψ ∈ W)
    {ψ : QubitSpace L} (hψW : ψ ∈ W) (hψ : ψ ≠ 0)
    (hmin : rayleighQuotient H ψ = minEnergy H W) :
    H ψ = (minEnergy H W : ℂ) • ψ := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
    (fun hbot ↦ hψ (by simpa [hbot] using hψW))
  have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos
  set hHW := hH.restrict_invariant hW
  set b := hHW.eigenvectorBasis rfl
  set ev := hHW.eigenvalues rfl
  let i₀ : Fin (Module.finrank ℂ W) := ⟨Module.finrank ℂ W - 1, by omega⟩
  have hE : minEnergy H W = ev i₀ := minEnergy_eq_last_eigenvalue hH hW rfl hpos
  obtain ⟨hdiff, hnn⟩ := spectral_gap_eq hH hW rfl hpos ⟨ψ, hψW⟩
  have hre : (⟪ψ, H ψ⟫_ℂ).re = ev i₀ * ‖ψ‖ ^ 2 := by
    rw [hE, rayleighQuotient_def] at hmin
    exact (div_eq_iff (by positivity)).mp hmin
  have hsum : ∑ i : Fin (Module.finrank ℂ W), (ev i - ev i₀) * ‖b.repr ⟨ψ, hψW⟩ i‖ ^ 2 = 0 := by
    linarith
  have hterm : ∀ i, (ev i - ev i₀) * ‖b.repr ⟨ψ, hψW⟩ i‖ ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum i (Finset.mem_univ i)
  have hw_eq : H.restrict hW ⟨ψ, hψW⟩ = (ev i₀ : ℂ) • ⟨ψ, hψW⟩ := by
    apply b.repr.injective
    ext i
    have hrepr : b.repr (H.restrict hW ⟨ψ, hψW⟩) i = (ev i : ℂ) * b.repr ⟨ψ, hψW⟩ i :=
      hHW.eigenvectorBasis_apply_self_apply rfl ⟨ψ, hψW⟩ i
    rw [hrepr, map_smul, PiLp.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hterm i) with h1 | h2
    · rw [sub_eq_zero.mp h1]
    · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp h2)]
  rw [hE]
  exact congrArg Subtype.val hw_eq

/-- Any operator commuting with $\mathcal{C}_{\mathrm{tot}}$ preserves `spinSectorHalf L k`. -/
lemma mapsTo_spinSectorHalf_of_commutator_casimir {L k : ℕ}
    {H : QubitSpace L →ₗ[ℂ] QubitSpace L} (hH : commutatorOp (casimirOp L) H = 0) :
    ∀ ψ ∈ spinSectorHalf L k, H ψ ∈ spinSectorHalf L k := by
  intro ψ hψ
  rw [mem_spinSectorHalf_iff] at hψ ⊢
  have hcomm := LinearMap.congr_fun hH ψ
  rw [commutatorOp_apply, LinearMap.zero_apply, sub_eq_zero] at hcomm
  rw [hcomm, hψ, map_smul]

/-- Any operator commuting with $\mathcal{C}_{\mathrm{tot}}$ preserves `spinSector L S`. -/
lemma mapsTo_spinSector_of_commutator_casimir {L S : ℕ}
    {H : QubitSpace L →ₗ[ℂ] QubitSpace L} (hH : commutatorOp (casimirOp L) H = 0) :
    ∀ ψ ∈ spinSector L S, H ψ ∈ spinSector L S := by
  rw [spinSector_eq_spinSectorHalf]; exact mapsTo_spinSectorHalf_of_commutator_casimir hH

/-- Any operator commuting with $S^+_{\mathrm{tot}}$ and $S^{(3)}_{\mathrm{tot}}$ preserves
`highestWeightSector L k`. -/
lemma mapsTo_highestWeightSector_of_commutator {L k : ℕ}
    {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (hPlus : commutatorOp (totalSpinPlus L) H = 0)
    (hZ : commutatorOp (totalSpinZ L) H = 0) :
    ∀ ψ ∈ highestWeightSector L k, H ψ ∈ highestWeightSector L k := by
  intro ψ hψ
  rw [mem_highestWeightSector_iff] at hψ ⊢
  have hp := LinearMap.congr_fun hPlus ψ
  have hz := LinearMap.congr_fun hZ ψ
  rw [commutatorOp_apply, LinearMap.zero_apply, sub_eq_zero] at hp hz
  exact ⟨by rw [hp, hψ.1, map_zero], by rw [hz, hψ.2, map_smul]⟩

/-- `ringHamiltonian L` preserves `spinSectorHalf L k`. -/
lemma mapsTo_spinSectorHalf_ringHamiltonian (L k : ℕ) :
    ∀ ψ ∈ spinSectorHalf L k, ringHamiltonian L ψ ∈ spinSectorHalf L k :=
  mapsTo_spinSectorHalf_of_commutator_casimir (commutatorOp_casimirOp_ringHamiltonian L)

/-- `ringHamiltonian L` preserves `spinSector L S`. -/
lemma mapsTo_spinSector_ringHamiltonian (L S : ℕ) :
    ∀ ψ ∈ spinSector L S, ringHamiltonian L ψ ∈ spinSector L S :=
  mapsTo_spinSector_of_commutator_casimir (commutatorOp_casimirOp_ringHamiltonian L)

/-- `ringHamiltonian L` preserves `highestWeightSector L k`. -/
lemma mapsTo_highestWeightSector_ringHamiltonian (L k : ℕ) :
    ∀ ψ ∈ highestWeightSector L k, ringHamiltonian L ψ ∈ highestWeightSector L k :=
  mapsTo_highestWeightSector_of_commutator (commutatorOp_totalSpinPlus_ringHamiltonian L)
    (commutatorOp_totalSpinZ_ringHamiltonian L)

/-- `openChainHamiltonian L` preserves `spinSectorHalf L k`. -/
lemma mapsTo_spinSectorHalf_openChainHamiltonian (L k : ℕ) :
    ∀ ψ ∈ spinSectorHalf L k, openChainHamiltonian L ψ ∈ spinSectorHalf L k :=
  mapsTo_spinSectorHalf_of_commutator_casimir (commutatorOp_casimirOp_openChainHamiltonian L)

/-- `openChainHamiltonian L` preserves `spinSector L S`. -/
lemma mapsTo_spinSector_openChainHamiltonian (L S : ℕ) :
    ∀ ψ ∈ spinSector L S, openChainHamiltonian L ψ ∈ spinSector L S :=
  mapsTo_spinSector_of_commutator_casimir (commutatorOp_casimirOp_openChainHamiltonian L)

/-- `openChainHamiltonian L` preserves `highestWeightSector L k`. -/
lemma mapsTo_highestWeightSector_openChainHamiltonian (L k : ℕ) :
    ∀ ψ ∈ highestWeightSector L k, openChainHamiltonian L ψ ∈ highestWeightSector L k :=
  mapsTo_highestWeightSector_of_commutator (commutatorOp_totalSpinPlus_openChainHamiltonian L)
    (commutatorOp_totalSpinZ_openChainHamiltonian L)

/-- `graphHamiltonian G` preserves `spinSectorHalf L k`. -/
lemma mapsTo_spinSectorHalf_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] (k : ℕ) :
    ∀ ψ ∈ spinSectorHalf L k, graphHamiltonian G ψ ∈ spinSectorHalf L k :=
  mapsTo_spinSectorHalf_of_commutator_casimir (commutatorOp_casimirOp_graphHamiltonian G)

/-- `graphHamiltonian G` preserves `spinSector L S`. -/
lemma mapsTo_spinSector_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] (S : ℕ) :
    ∀ ψ ∈ spinSector L S, graphHamiltonian G ψ ∈ spinSector L S :=
  mapsTo_spinSector_of_commutator_casimir (commutatorOp_casimirOp_graphHamiltonian G)

/-- `graphHamiltonian G` preserves `highestWeightSector L k`. -/
lemma mapsTo_highestWeightSector_graphHamiltonian {L : ℕ} (G : SimpleGraph (Fin L))
    [DecidableRel G.Adj] (k : ℕ) :
    ∀ ψ ∈ highestWeightSector L k, graphHamiltonian G ψ ∈ highestWeightSector L k :=
  mapsTo_highestWeightSector_of_commutator (commutatorOp_totalSpinPlus_graphHamiltonian G)
    (commutatorOp_totalSpinZ_graphHamiltonian G)

end RayleighRitz

/-! ### Highest-weight reduction -/

section HighestWeightReduction

private lemma commutatorOp_totalSpinPlus_of_xy {L : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (hX : commutatorOp (totalSpinX L) H = 0) (hY : commutatorOp (totalSpinY L) H = 0) :
    commutatorOp (totalSpinPlus L) H = 0 := by
  have hx : totalSpinX L ∘ₗ H = H ∘ₗ totalSpinX L :=
    sub_eq_zero.mp (by simpa [commutatorOp_def] using hX)
  have hy : totalSpinY L ∘ₗ H = H ∘ₗ totalSpinY L :=
    sub_eq_zero.mp (by simpa [commutatorOp_def] using hY)
  rw [totalSpinPlus_eq, commutatorOp_def, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, hx, hy, sub_self]

private lemma commutatorOp_casimirOp_of_xyz {L : ℕ} {H : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (hX : commutatorOp (totalSpinX L) H = 0) (hY : commutatorOp (totalSpinY L) H = 0)
    (hZ : commutatorOp (totalSpinZ L) H = 0) :
    commutatorOp (casimirOp L) H = 0 := by
  have hsq : ∀ S : QubitSpace L →ₗ[ℂ] QubitSpace L,
      commutatorOp S H = 0 → (S ∘ₗ S) ∘ₗ H = H ∘ₗ (S ∘ₗ S) := by
    intro S hS
    have hSH : S ∘ₗ H = H ∘ₗ S := sub_eq_zero.mp (by simpa [commutatorOp_def] using hS)
    rw [LinearMap.comp_assoc, hSH, ← LinearMap.comp_assoc, hSH, LinearMap.comp_assoc]
  rw [casimirOp_def, commutatorOp_def, LinearMap.add_comp, LinearMap.add_comp,
    LinearMap.comp_add, LinearMap.comp_add, hsq _ hX, hsq _ hY, hsq _ hZ, sub_self]

private lemma mapsTo_eigenspace_inter {L k : ℕ} {H A : QubitSpace L →ₗ[ℂ] QubitSpace L} {E : ℝ}
    (hAH : commutatorOp A H = 0) (hAC : commutatorOp (casimirOp L) A = 0) :
    ∀ ψ ∈ LinearMap.ker (H - (E : ℂ) • LinearMap.id) ⊓ spinSectorHalf L k,
      A ψ ∈ LinearMap.ker (H - (E : ℂ) • LinearMap.id) ⊓ spinSectorHalf L k := by
  intro ψ hψ
  rw [Submodule.mem_inf, LinearMap.mem_ker] at hψ ⊢
  have hψE : H ψ = (E : ℂ) • ψ := sub_eq_zero.mp (by simpa using hψ.1)
  have hcomm := LinearMap.congr_fun hAH ψ
  rw [commutatorOp_apply, LinearMap.zero_apply, sub_eq_zero] at hcomm
  refine ⟨?_, mapsTo_spinSectorHalf_of_commutator_casimir hAC ψ hψ.2⟩
  simp [← hcomm, hψE]

/-- Highest-weight reduction: for any symmetric operator `H` commuting with
$S^{(1)}_{\mathrm{tot}}, S^{(2)}_{\mathrm{tot}}, S^{(3)}_{\mathrm{tot}}$, the minimum energy on
`spinSectorHalf L k` equals the minimum energy on `highestWeightSector L k` whenever the latter is
nontrivial. -/
theorem minEnergy_spinSectorHalf_eq_highestWeightSector {L k : ℕ}
    {H : QubitSpace L →ₗ[ℂ] QubitSpace L} (hH : H.IsSymmetric)
    (hX : commutatorOp (totalSpinX L) H = 0) (hY : commutatorOp (totalSpinY L) H = 0)
    (hZ : commutatorOp (totalSpinZ L) H = 0) (hne : highestWeightSector L k ≠ ⊥) :
    minEnergy H (spinSectorHalf L k) = minEnergy H (highestWeightSector L k) := by
  have hPlus := commutatorOp_totalSpinPlus_of_xy hX hY
  have hCas := commutatorOp_casimirOp_of_xyz hX hY hZ
  have hW_spin := mapsTo_spinSectorHalf_of_commutator_casimir (k := k) hCas
  have hW_hw := mapsTo_highestWeightSector_of_commutator (k := k) hPlus hZ
  have hspin_ne : spinSectorHalf L k ≠ ⊥ := fun hbot ↦
    hne (le_bot_iff.mp (hbot ▸ highestWeightSector_le_spinSectorHalf L k))
  refine le_antisymm ?_ ?_
  · obtain ⟨ψ, hψ_hw, hψ_norm, hψ_eig⟩ := exists_minEnergy_eigenvector hH hW_hw hne
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ_norm; norm_num at hψ_norm
    exact minEnergy_le_of_eigenvector hH hW_spin
      (highestWeightSector_le_spinSectorHalf L k hψ_hw) hψ_ne hψ_eig
  · obtain ⟨ψ₀, hψ₀_spin, hψ₀_norm, hψ₀_eig⟩ := exists_minEnergy_eigenvector hH hW_spin hspin_ne
    set E := minEnergy H (spinSectorHalf L k)
    let V : Submodule ℂ (QubitSpace L) :=
      LinearMap.ker (H - (E : ℂ) • LinearMap.id) ⊓ spinSectorHalf L k
    have hV_ne : V ≠ ⊥ := by
      have hψ₀V : ψ₀ ∈ V := ⟨by simp [LinearMap.mem_ker, hψ₀_eig], hψ₀_spin⟩
      have hψ₀_ne : ψ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ₀_norm; norm_num at hψ₀_norm
      exact fun hbot ↦ hψ₀_ne (by simpa [hbot] using hψ₀V)
    have hVZ := mapsTo_eigenspace_inter (k := k) (E := E) hZ (commutatorOp_casimirOp_totalSpinZ L)
    have hVPlus := mapsTo_eigenspace_inter (k := k) (E := E) hPlus
      (commutatorOp_casimirOp_totalSpinPlus L)
    have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV_ne
    have hpos : 0 < Module.finrank ℂ V := Module.finrank_pos
    set hSZ : ((totalSpinZ L).restrict hVZ).IsSymmetric :=
      (isSymmetric_totalSpinZ L).restrict_invariant hVZ
    let i₀ : Fin (Module.finrank ℂ V) := ⟨0, hpos⟩
    let φ : QubitSpace L := (hSZ.eigenvectorBasis rfl i₀ : QubitSpace L)
    let m : ℝ := hSZ.eigenvalues rfl i₀
    have hφV : φ ∈ V := (hSZ.eigenvectorBasis rfl i₀).2
    have hφ_norm : ‖φ‖ = 1 := (hSZ.eigenvectorBasis rfl).orthonormal.1 i₀
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hφ_norm; norm_num at hφ_norm
    have hφ_z : totalSpinZ L φ = (m : ℂ) • φ :=
      congrArg Subtype.val (hSZ.apply_eigenvectorBasis rfl i₀)
    have hφ_plus : totalSpinPlus L φ = 0 := by
      by_contra hne_p
      have hzp : totalSpinZ L (totalSpinPlus L φ) = ((m + 1 : ℝ) : ℂ) • totalSpinPlus L φ := by
        have hcomm := LinearMap.congr_fun (commutatorOp_totalSpinZ_totalSpinPlus L) φ
        rw [commutatorOp_apply, sub_eq_iff_eq_add] at hcomm
        rw [hcomm, hφ_z, map_smul]; push_cast; rw [add_smul, one_smul, add_comm]
      have hEigV : Module.End.HasEigenvalue ((totalSpinZ L).restrict hVZ) ((m + 1 : ℝ) : ℂ) :=
        Module.End.hasEigenvalue_of_hasEigenvector
          (x := ⟨totalSpinPlus L φ, hVPlus φ hφV⟩)
          ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext hzp),
            fun h0 ↦ hne_p (congrArg Subtype.val h0)⟩
      obtain ⟨j, hj⟩ := hSZ.exists_eigenvalues_eq rfl hEigV
      have hjr : hSZ.eigenvalues rfl j = m + 1 := Complex.ofReal_inj.mp hj
      have hle : hSZ.eigenvalues rfl j ≤ m :=
        hSZ.eigenvalues_antitone rfl (Nat.zero_le j.1 : i₀ ≤ j)
      linarith
    have hm_nonneg : 0 ≤ m := by
      have hns := norm_sq_totalSpinMinus_sub_totalSpinPlus L φ
      rw [hφ_plus, norm_zero, zero_pow two_ne_zero, sub_zero, hφ_z, inner_smul_right,
        Complex.re_ofReal_mul, re_inner_self_eq_norm_sq, hφ_norm, one_pow, mul_one] at hns
      linarith [sq_nonneg ‖totalSpinMinus L φ‖]
    have hcas_m : casimirOp L φ = ((m : ℂ) * ((m : ℂ) + 1)) • φ := by
      rw [casimirOp_eq_z_sq_add_z_add_minus_plus]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hφ_plus, hφ_z, map_smul, map_zero,
        add_zero, smul_smul, ← add_smul]
      congr 1; ring
    have hquad_c : (m : ℂ) * ((m : ℂ) + 1) = ((k : ℂ) / 2) * ((k : ℂ) / 2 + 1) :=
      smul_left_injective ℂ hφ_ne (hcas_m.symm.trans (mem_spinSectorHalf_iff.mp hφV.2))
    have hquad : m * (m + 1) = ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) := by
      simpa [Complex.mul_re, Complex.add_re, Complex.div_ofNat_re] using congrArg Complex.re hquad_c
    have hm_eq : m = (k : ℝ) / 2 := by
      have hfac : (m - (k : ℝ) / 2) * (m + (k : ℝ) / 2 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
    have hφ_hw : φ ∈ highestWeightSector L k := by
      rw [mem_highestWeightSector_iff]
      exact ⟨hφ_plus, by rw [hφ_z, hm_eq]; push_cast; rfl⟩
    have hφ_eig : H φ = (E : ℂ) • φ := sub_eq_zero.mp (by simpa using hφV.1)
    exact minEnergy_le_of_eigenvector hH hW_hw hφ_hw hφ_ne hφ_eig

/-- Highest-weight reduction specialized to the spin-ring Hamiltonian. -/
theorem ringMinEnergy_eq_highestWeightSector {L S : ℕ}
    (hne : highestWeightSector L (2 * S) ≠ ⊥) :
    ringMinEnergy L S = minEnergy (ringHamiltonian L) (highestWeightSector L (2 * S)) := by
  rw [ringMinEnergy_def, spinSector_eq_spinSectorHalf]
  exact minEnergy_spinSectorHalf_eq_highestWeightSector (isSymmetric_ringHamiltonian L)
    (commutatorOp_totalSpinX_ringHamiltonian L) (commutatorOp_totalSpinY_ringHamiltonian L)
    (commutatorOp_totalSpinZ_ringHamiltonian L) hne

/-- Highest-weight reduction specialized to the open-chain Hamiltonian. -/
theorem openChainMinEnergy_eq_highestWeightSector {L S : ℕ}
    (hne : highestWeightSector L (2 * S) ≠ ⊥) :
    openChainMinEnergy L S =
      minEnergy (openChainHamiltonian L) (highestWeightSector L (2 * S)) := by
  rw [openChainMinEnergy_def, spinSector_eq_spinSectorHalf]
  exact minEnergy_spinSectorHalf_eq_highestWeightSector (isSymmetric_openChainHamiltonian L)
    (commutatorOp_totalSpinX_openChainHamiltonian L)
    (commutatorOp_totalSpinY_openChainHamiltonian L)
    (commutatorOp_totalSpinZ_openChainHamiltonian L) hne

end HighestWeightReduction

/-! ### Exact ferromagnetic vacuum (`S = L/2`) -/

section FerromagneticVacuum

/-- The all-up ferromagnetic state $|\uparrow\cdots\uparrow\rangle$ lies in
`spinSector L (L / 2)` for even $L$. -/
lemma allUp_mem_spinSector {L : ℕ} (hL : Even L) :
    ket (fun _ : Fin L ↦ false) ∈ spinSector L (L / 2) := by
  have h2 : 2 * (L / 2) = L := by obtain ⟨m, rfl⟩ := hL; omega
  rw [spinSector_eq_spinSectorHalf, h2]
  refine highestWeightSector_le_spinSectorHalf L L (mem_highestWeightSector_iff.mpr ⟨?_, ?_⟩)
  · rw [totalSpinPlus_def, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun α _ ↦ by simp [spinPlus_ket]
  · rw [totalSpinZ_ket, show downCount (fun _ : Fin L ↦ false) = 0 by simp [downCount_def]]; simp

/-- The spin-ring Hamiltonian annihilates $|\uparrow\cdots\uparrow\rangle$ for $L \ne 1$. -/
lemma ringHamiltonian_allUp (L : ℕ) (hL : L ≠ 1) :
    ringHamiltonian L (ket (fun _ : Fin L ↦ false)) = 0 := by
  rw [ringHamiltonian_def, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [heisenbergBond_ket (finRotate_ne_self hL α)]
  exact smul_eq_zero.mpr (Or.inr (sub_self _))

/-- The open-chain Hamiltonian annihilates $|\uparrow\cdots\uparrow\rangle$. -/
lemma openChainHamiltonian_allUp (L : ℕ) :
    openChainHamiltonian L (ket (fun _ : Fin L ↦ false)) = 0 := by
  rw [openChainHamiltonian_def, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hne : (⟨α.1, by omega⟩ : Fin L) ≠ ⟨α.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  rw [heisenbergBond_ket hne]
  exact smul_eq_zero.mpr (Or.inr (sub_self _))

/-- Minimum spin-ring energy in the maximal total-spin sector $S = L/2$ is $0$ for even $L \ge 2$.
-/
theorem ringMinEnergy_top_eq_zero {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) :
    ringMinEnergy L (L / 2) = 0 := by
  have hL1 : L ≠ 1 := by omega
  rw [ringMinEnergy_def]
  refine eq_minEnergy_of_le_rayleighQuotient (allUp_mem_spinSector hL) (ket_ne_zero _) ?_
    (fun ψ _ _ ↦ div_nonneg (re_inner_ringHamiltonian_nonneg hL1 ψ) (sq_nonneg _))
  rw [rayleighQuotient_def, ringHamiltonian_allUp L hL1, inner_zero_right, Complex.zero_re,
    zero_div]

/-- Minimum open-chain energy in the maximal total-spin sector $S = L/2$ is $0$ for even $L$. -/
theorem openChainMinEnergy_top_eq_zero {L : ℕ} (hL : Even L) :
    openChainMinEnergy L (L / 2) = 0 := by
  rw [openChainMinEnergy_def]
  refine eq_minEnergy_of_le_rayleighQuotient (allUp_mem_spinSector hL) (ket_ne_zero _) ?_
    (fun ψ _ _ ↦ div_nonneg (re_inner_openChainHamiltonian_nonneg L ψ) (sq_nonneg _))
  rw [rayleighQuotient_def, openChainHamiltonian_allUp L, inner_zero_right, Complex.zero_re,
    zero_div]

end FerromagneticVacuum

/-! ### Conjecture and FOEL predicates -/

section Conjectures

/-- Conjecture on singlet FOEL violation for spin rings (Section 2, lines 342–344): for every
even $L \ge 4$, $E_{\min}^{\mathrm{FM}}(0; T_L) \le E_{\min}^{\mathrm{FM}}(1; T_L)$, with strict
inequality for $L > 4$. -/
def SingletFOELViolationConjecture : Prop :=
  ∀ L : ℕ, Even L → 4 ≤ L →
    ringMinEnergy L 0 ≤ ringMinEnergy L 1 ∧ (4 < L → ringMinEnergy L 0 < ringMinEnergy L 1)

/-- Ferromagnetic ordering of energy levels at level $n$ on a graph $\mathcal{G}$ (Section 2,
lines 384–388, ferromagnetic direction):
$E_{\min}^{\mathrm{FM}}(L/2 - n + 1; \mathcal{G}) <
E_{\min}^{\mathrm{FM}}(L/2 - n; \mathcal{G})$. -/
def SatisfiesFOEL {L : ℕ} (G : SimpleGraph (Fin L)) [DecidableRel G.Adj] (n : ℕ) : Prop :=
  graphMinEnergy G (L / 2 - n + 1) < graphMinEnergy G (L / 2 - n)

/-- Definitional unfolding of `SingletFOELViolationConjecture`. -/
lemma SingletFOELViolationConjecture_def :
    SingletFOELViolationConjecture ↔
      ∀ L : ℕ, Even L → 4 ≤ L →
        ringMinEnergy L 0 ≤ ringMinEnergy L 1 ∧
          (4 < L → ringMinEnergy L 0 < ringMinEnergy L 1) := by rfl

/-- Definitional unfolding of `SatisfiesFOEL`. -/
lemma SatisfiesFOEL_def {L : ℕ} (G : SimpleGraph (Fin L)) [DecidableRel G.Adj] (n : ℕ) :
    SatisfiesFOEL G n ↔
      graphMinEnergy G (L / 2 - n + 1) < graphMinEnergy G (L / 2 - n) := by rfl

end Conjectures

/-! ### Singlet $\mathrm{SU}(2)$ expectation identities -/

section SingletExpectations

private lemma inner_commutatorOp_eq_zero_of_symm {L : ℕ} {S A : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {Θ : QubitSpace L} (hS : S.IsSymmetric) (hSΘ : S Θ = 0) :
    ⟪Θ, commutatorOp S A Θ⟫_ℂ = 0 := by
  rw [commutatorOp_apply, inner_sub_right, hSΘ, map_zero, inner_zero_right, sub_zero,
    ← hS Θ (A Θ), hSΘ, inner_zero_left]

/-- For a singlet state $\Theta$, $\langle\Theta, [S^{(1)}_{\mathrm{tot}}, A]\Theta\rangle = 0$. -/
lemma singlet_inner_commutator_totalSpinX {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (A : QubitSpace L →ₗ[ℂ] QubitSpace L) :
    ⟪Θ, commutatorOp (totalSpinX L) A Θ⟫_ℂ = 0 :=
  inner_commutatorOp_eq_zero_of_symm (isSymmetric_totalSpinX L)
    (mem_spinSector_zero_iff_totalSpin_eq_zero.mp hΘ).1

/-- For a singlet state $\Theta$, $\langle\Theta, [S^{(2)}_{\mathrm{tot}}, A]\Theta\rangle = 0$. -/
lemma singlet_inner_commutator_totalSpinY {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (A : QubitSpace L →ₗ[ℂ] QubitSpace L) :
    ⟪Θ, commutatorOp (totalSpinY L) A Θ⟫_ℂ = 0 :=
  inner_commutatorOp_eq_zero_of_symm (isSymmetric_totalSpinY L)
    (mem_spinSector_zero_iff_totalSpin_eq_zero.mp hΘ).2.1

/-- For a singlet state $\Theta$, $\langle\Theta, [S^{(3)}_{\mathrm{tot}}, A]\Theta\rangle = 0$. -/
lemma singlet_inner_commutator_totalSpinZ {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (A : QubitSpace L →ₗ[ℂ] QubitSpace L) :
    ⟪Θ, commutatorOp (totalSpinZ L) A Θ⟫_ℂ = 0 :=
  inner_commutatorOp_eq_zero_of_symm (isSymmetric_totalSpinZ L)
    (mem_spinSector_zero_iff_totalSpin_eq_zero.mp hΘ).2.2

private lemma commutatorOp_comp_right {L : ℕ} (C A B : QubitSpace L →ₗ[ℂ] QubitSpace L) :
    commutatorOp C (A ∘ₗ B) = commutatorOp C A ∘ₗ B + A ∘ₗ commutatorOp C B := by
  ext ψ x
  simp only [commutatorOp_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub,
    PiLp.add_apply, PiLp.sub_apply]
  ring

private lemma commutatorOp_sum_site {L : ℕ} {S B C : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (f : Fin L → QubitSpace L →ₗ[ℂ] QubitSpace L) (hS : S = ∑ γ : Fin L, f γ)
    (α : Fin L) (hsame : commutatorOp (f α) B = C)
    (hne : ∀ γ, γ ≠ α → commutatorOp (f γ) B = 0) :
    commutatorOp S B = C := by
  have hsum : commutatorOp S B = ∑ γ : Fin L, commutatorOp (f γ) B := by
    rw [hS, commutatorOp_def, linearMap_sum_comp, linearMap_comp_sum, ← Finset.sum_sub_distrib]; rfl
  rw [hsum, Finset.sum_eq_single α]
  · exact hsame
  · intro γ _ hγα; exact hne γ hγα
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma comm_zero {L : ℕ} {A B : QubitSpace L →ₗ[ℂ] QubitSpace L} (h : A ∘ₗ B = B ∘ₗ A) :
    commutatorOp A B = 0 := by rw [commutatorOp_def, h, sub_self]

private lemma comm_neg_smul {L : ℕ} {A B C : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (h : commutatorOp B A = Complex.I • C) : commutatorOp A B = (-Complex.I) • C := by
  rw [commutatorOp_def] at h ⊢; rw [← neg_sub, h, ← neg_smul]

/-- $\mathrm{SU}(2)$ singlet isotropy: $\langle\Theta, S^{(1)}_\alpha S^{(1)}_\beta \Theta\rangle =
\langle\Theta, S^{(2)}_\alpha S^{(2)}_\beta \Theta\rangle$. -/
lemma singlet_inner_spinX_eq_spinY {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (α β : Fin L) :
    ⟪Θ, spinX α (spinX β Θ)⟫_ℂ = ⟪Θ, spinY α (spinY β Θ)⟫_ℂ := by
  have h1 : commutatorOp (totalSpinZ L) (spinX α) = Complex.I • spinY α :=
    commutatorOp_sum_site spinZ (totalSpinZ_def L) α (commutatorOp_spinZ_spinX_same α)
      fun γ h ↦ comm_zero (spinZ_spinX_comm h)
  have h2 : commutatorOp (totalSpinZ L) (spinY β) = (-Complex.I) • spinX β :=
    commutatorOp_sum_site spinZ (totalSpinZ_def L) β
      (comm_neg_smul (commutatorOp_spinY_spinZ_same β))
      fun γ h ↦ comm_zero (spinY_spinZ_comm h.symm).symm
  have h := singlet_inner_commutator_totalSpinZ hΘ (spinX α ∘ₗ spinY β)
  rw [commutatorOp_comp_right, h1, h2] at h
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    inner_add_right, inner_smul_right] at h
  have hmul : Complex.I * (⟪Θ, spinY α (spinY β Θ)⟫_ℂ - ⟪Θ, spinX α (spinX β Θ)⟫_ℂ) = 0 := by
    linear_combination h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)).symm

/-- $\mathrm{SU}(2)$ singlet isotropy: $\langle\Theta, S^{(2)}_\alpha S^{(2)}_\beta \Theta\rangle =
\langle\Theta, S^{(3)}_\alpha S^{(3)}_\beta \Theta\rangle$. -/
lemma singlet_inner_spinY_eq_spinZ {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (α β : Fin L) :
    ⟪Θ, spinY α (spinY β Θ)⟫_ℂ = ⟪Θ, spinZ α (spinZ β Θ)⟫_ℂ := by
  have h1 : commutatorOp (totalSpinX L) (spinY α) = Complex.I • spinZ α :=
    commutatorOp_sum_site spinX (totalSpinX_def L) α (commutatorOp_spinX_spinY_same α)
      fun γ h ↦ comm_zero (spinX_spinY_comm h)
  have h2 : commutatorOp (totalSpinX L) (spinZ β) = (-Complex.I) • spinY β :=
    commutatorOp_sum_site spinX (totalSpinX_def L) β
      (comm_neg_smul (commutatorOp_spinZ_spinX_same β))
      fun γ h ↦ comm_zero (spinZ_spinX_comm h.symm).symm
  have h := singlet_inner_commutator_totalSpinX hΘ (spinY α ∘ₗ spinZ β)
  rw [commutatorOp_comp_right, h1, h2] at h
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    inner_add_right, inner_smul_right] at h
  have hmul : Complex.I * (⟪Θ, spinZ α (spinZ β Θ)⟫_ℂ - ⟪Θ, spinY α (spinY β Θ)⟫_ℂ) = 0 := by
    linear_combination h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)).symm

/-- $\mathrm{SU}(2)$ singlet isotropy: $\langle\Theta, S^{(1)}_\alpha S^{(1)}_\beta \Theta\rangle =
\langle\Theta, S^{(3)}_\alpha S^{(3)}_\beta \Theta\rangle$. -/
lemma singlet_inner_spinX_eq_spinZ {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (α β : Fin L) :
    ⟪Θ, spinX α (spinX β Θ)⟫_ℂ = ⟪Θ, spinZ α (spinZ β Θ)⟫_ℂ :=
  (singlet_inner_spinX_eq_spinY hΘ α β).trans (singlet_inner_spinY_eq_spinZ hΘ α β)

/-- Vanishing of off-diagonal $x$-$y$ spin correlations in a singlet state. -/
lemma singlet_inner_spinX_spinY_eq_zero {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (α β : Fin L) :
    ⟪Θ, spinX α (spinY β Θ)⟫_ℂ = 0 := by
  have h1 : commutatorOp (totalSpinX L) (spinX α) = 0 :=
    commutatorOp_sum_site spinX (totalSpinX_def L) α (comm_zero (spinX_comm α α))
      fun γ _ ↦ comm_zero (spinX_comm γ α)
  have h2 : commutatorOp (totalSpinX L) (spinZ β) = (-Complex.I) • spinY β :=
    commutatorOp_sum_site spinX (totalSpinX_def L) β
      (comm_neg_smul (commutatorOp_spinZ_spinX_same β))
      fun γ h ↦ comm_zero (spinZ_spinX_comm h.symm).symm
  have h := singlet_inner_commutator_totalSpinX hΘ (spinX α ∘ₗ spinZ β)
  rw [commutatorOp_comp_right, h1, h2] at h
  simp only [LinearMap.zero_comp, zero_add, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

/-- Vanishing of off-diagonal $y$-$x$ spin correlations in a singlet state. -/
lemma singlet_inner_spinY_spinX_eq_zero {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (α β : Fin L) :
    ⟪Θ, spinY α (spinX β Θ)⟫_ℂ = 0 := by
  have h1 : commutatorOp (totalSpinY L) (spinY α) = 0 :=
    commutatorOp_sum_site spinY (totalSpinY_def L) α (comm_zero (spinY_comm α α))
      fun γ _ ↦ comm_zero (spinY_comm γ α)
  have h2 : commutatorOp (totalSpinY L) (spinZ β) = Complex.I • spinX β :=
    commutatorOp_sum_site spinY (totalSpinY_def L) β (commutatorOp_spinY_spinZ_same β)
      fun γ h ↦ comm_zero (spinY_spinZ_comm h)
  have h := singlet_inner_commutator_totalSpinY hΘ (spinY α ∘ₗ spinZ β)
  rw [commutatorOp_comp_right, h1, h2] at h
  simp only [LinearMap.zero_comp, zero_add, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- Singlet ladder expectation $\langle\Theta, S^+_\alpha S^-_\beta \Theta\rangle =
2 \langle\Theta, S^{(3)}_\alpha S^{(3)}_\beta \Theta\rangle$. -/
lemma singlet_inner_spinPlus_spinMinus_eq_two_spinZ {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (α β : Fin L) :
    ⟪Θ, spinPlus α (spinMinus β Θ)⟫_ℂ = 2 * ⟪Θ, spinZ α (spinZ β Θ)⟫_ℂ := by
  rw [spinPlus_def, spinMinus_def]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    inner_add_right, inner_sub_right, inner_smul_right]
  rw [singlet_inner_spinX_eq_spinZ hΘ α β, singlet_inner_spinY_eq_spinZ hΘ α β,
    singlet_inner_spinX_spinY_eq_zero hΘ α β, singlet_inner_spinY_spinX_eq_zero hΘ α β]
  linear_combination -⟪Θ, spinZ α (spinZ β Θ)⟫_ℂ * Complex.I_sq

/-- Singlet ladder expectation $\langle\Theta, S^-_\alpha S^+_\beta \Theta\rangle =
2 \langle\Theta, S^{(3)}_\alpha S^{(3)}_\beta \Theta\rangle$. -/
lemma singlet_inner_spinMinus_spinPlus_eq_two_spinZ {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (α β : Fin L) :
    ⟪Θ, spinMinus α (spinPlus β Θ)⟫_ℂ = 2 * ⟪Θ, spinZ α (spinZ β Θ)⟫_ℂ := by
  rw [spinMinus_def, spinPlus_def]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul,
    inner_add_right, inner_sub_right, inner_smul_right]
  rw [singlet_inner_spinX_eq_spinZ hΘ α β, singlet_inner_spinY_eq_spinZ hΘ α β,
    singlet_inner_spinX_spinY_eq_zero hΘ α β, singlet_inner_spinY_spinX_eq_zero hΘ α β]
  linear_combination -⟪Θ, spinZ α (spinZ β Θ)⟫_ℂ * Complex.I_sq

/-- Nearest-neighbor spin-$z$ correlation sum rule for a unit singlet eigenvector of
$H^{\mathrm{FM}}(T_L)$:
$\sum_{\alpha} \langle\Theta, S^{(3)}_\alpha S^{(3)}_{[\alpha+1]}\Theta\rangle = (L/4 - E)/3$. -/
theorem singlet_sum_spinZ_ring {L : ℕ} {Θ : QubitSpace L} {E : ℝ}
    (hΘ : Θ ∈ spinSector L 0) (hnorm : ‖Θ‖ = 1)
    (heig : ringHamiltonian L Θ = (E : ℂ) • Θ) :
    ∑ α : Fin L, ⟪Θ, spinZ α (spinZ (finRotate L α) Θ)⟫_ℂ = ((L : ℂ) / 4 - (E : ℂ)) / 3 := by
  have h1 : ⟪Θ, Θ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  have hE : ⟪Θ, ringHamiltonian L Θ⟫_ℂ = (E : ℂ) := by rw [heig, inner_smul_right, h1, mul_one]
  have hexp : ⟪Θ, ringHamiltonian L Θ⟫_ℂ =
      (L : ℂ) / 4 - 3 * ∑ α : Fin L, ⟪Θ, spinZ α (spinZ (finRotate L α) Θ)⟫_ℂ := by
    rw [ringHamiltonian_def, LinearMap.sum_apply, inner_sum]
    have hterm : ∀ α : Fin L, ⟪Θ, heisenbergBond α (finRotate L α) Θ⟫_ℂ =
        (1 / 4 : ℂ) - 3 * ⟪Θ, spinZ α (spinZ (finRotate L α) Θ)⟫_ℂ := by
      intro α
      rw [heisenbergBond_def]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
        inner_sub_right, inner_neg_right, inner_smul_right, h1, mul_one]
      rw [singlet_inner_spinX_eq_spinZ hΘ α (finRotate L α),
        singlet_inner_spinY_eq_spinZ hΘ α (finRotate L α)]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hE] at hexp
  linear_combination (1 / 3 : ℂ) * hexp

end SingletExpectations

end Papers.arxiv_2307_12773
