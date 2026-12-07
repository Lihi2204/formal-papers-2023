module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.AdjointInclusion
public import Papers.arxiv_2311_12870.BosonSymmetrization

/-!
# Self-Adjointness of $\hat H_\mathrm{I}$ (Proposition 1) and Boson Symmetrization

This module completes the formalization of Section 8 and Appendix A of Mads J. Damgaard,
*Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v4`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 3 & Section 8, Proposition 1 (`\label{prop_1}`, `main.tex` lines 379–382, 2761–2763):
  `diracInteractionOp_le_adjoint`, `adjoint_domain_eq_domain`, `diracInteractionOp_adjoint_eq`,
  `isSelfAdjoint_diracInteractionOp`, `isClosed_diracInteractionOp`,
  `adjoint_apply_of_mem_domain`, `proposition_1`.
* Appendix A (`\label{app_symmetrize}`, `main.tex` lines 2785–2806):
  `symmetrizeFock_mem_domain`, `diracInteractionOp_symmetrizeFock`,
  `isInvariant_symFockSubmodule`, `isInvariant_symFockSubmodule_orthogonal`,
  `isReducing_symFockSubmodule`, `symDiracInteractionOp`,
  `mem_symDiracInteractionOp_domain_iff`, `symDiracInteractionOp_apply`,
  `dense_domain_symDiracInteractionOp`, `isFormalAdjoint_symDiracInteractionOp`,
  `isSelfAdjoint_symDiracInteractionOp`, `proposition_1_symmetrized`,
  `inner_symmetrizeFock_diracInteractionOp`, `symFockSubmodule_mem_adjoint_domain_iff`.
* Standing non-vacuity witnesses: `exists_nonzero_mem_diracInteractionOp_domain`,
  `exists_nonzero_mem_symDiracInteractionOp_domain`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

private theorem measurePreserving_permCoord_config_sa {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : ConfigSpace n ↦ (permCoord σ x.1, x.2)) volume volume :=
  (measurePreserving_permCoord σ).prod (MeasurePreserving.id volume)

private theorem symmetrizeFn_congr_ae_sa {n : ℕ} {f g : ConfigSpace n → ℂ} (hfg : f =ᵐ[volume] g) :
    symmetrizeFn n f =ᵐ[volume] symmetrizeFn n g := by
  filter_upwards [eventually_all.mpr fun σ : Equiv.Perm (Fin n) ↦
    (measurePreserving_permCoord_config_sa σ).quasiMeasurePreserving.ae_eq_comp hfg] with x hx
  dsimp only [Function.comp_apply] at hx
  simp only [symmetrizeFn_apply, hx]

private theorem symmetrizeSector_zero_self (f : SectorHilbert 0) : symmetrizeSector 0 f = f := by
  apply Lp.ext
  refine (coeFn_symmetrizeSector 0 f).trans (Eventually.of_forall fun x ↦ ?_)
  rw [symmetrizeFn_apply]
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := Finset.univ_unique
  rw [h1, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one]
  simp only [inv_one, Complex.ofReal_one, one_mul]
  congr 1
  exact Prod.ext (Subsingleton.elim _ _) rfl

/-! ### 1. Section 8 Self-Adjointness of $\hat H_\mathrm{I}$ and Proposition 1 -/

/-- Because $\hat H_\mathrm{I}$ is symmetric and densely defined, its adjoint extends
$\hat H_\mathrm{I}$: $\hat H_\mathrm{I} \le \hat H_\mathrm{I}^*$. -/
theorem diracInteractionOp_le_adjoint : diracInteractionOp ≤ diracInteractionOp.adjoint :=
  isFormalAdjoint_diracInteractionOp.le_adjoint dense_domain_diracInteractionOp

/-- Exact domain equality (`main.tex` line 2761):
$\mathrm{Dom}(\hat H_\mathrm{I}^*) = \mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem adjoint_domain_eq_domain :
    diracInteractionOp.adjoint.domain = diracInteractionOp.domain :=
  le_antisymm adjoint_domain_le_domain diracInteractionOp_le_adjoint.1

/-- Operator adjoint identity $\hat H_\mathrm{I}^* = \hat H_\mathrm{I}$. -/
theorem diracInteractionOp_adjoint_eq : diracInteractionOp.adjoint = diracInteractionOp :=
  (LinearPMap.eq_of_le_of_domain_eq diracInteractionOp_le_adjoint
    adjoint_domain_eq_domain.symm).symm

/-- **Section 8 Self-Adjointness Theorem** (`main.tex` line 2761):
$\hat H_\mathrm{I}$ is self-adjoint on $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$. -/
theorem isSelfAdjoint_diracInteractionOp : IsSelfAdjoint diracInteractionOp :=
  LinearPMap.isSelfAdjoint_def.mpr diracInteractionOp_adjoint_eq

/-- Because $\hat H_\mathrm{I} = \hat H_\mathrm{I}^*$ is densely defined and self-adjoint, its graph
is closed in $\mathbf{H} \times \mathbf{H}$. -/
theorem isClosed_diracInteractionOp : diracInteractionOp.IsClosed := by
  rw [← diracInteractionOp_adjoint_eq]
  exact LinearPMap.adjoint_isClosed dense_domain_diracInteractionOp

/-- Action identity on $\mathrm{Dom}(\hat H_\mathrm{I})$ (`main.tex` line 2761):
$\hat H_\mathrm{I}^* \psi = \hat H_\mathrm{I} \psi$ for every
$\psi \in \mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem adjoint_apply_of_mem_domain {ψ : FockHilbert} (hψ : ψ ∈ diracInteractionOp.domain)
    (hψ' : ψ ∈ diracInteractionOp.adjoint.domain) :
    diracInteractionOp.adjoint ⟨ψ, hψ'⟩ = diracInteractionOp ⟨ψ, hψ⟩ :=
  LinearPMap.adjoint_apply_eq dense_domain_diracInteractionOp ⟨ψ, hψ'⟩ fun x ↦
    isFormalAdjoint_diracInteractionOp ⟨ψ, hψ⟩ x

/-- **Proposition 1** (`main.tex` lines 379–382, `\label{prop_1}`):
$\mathrm{Dom}(\hat H_\mathrm{I})$ is dense in $\mathbf{H}$ and $\hat H_\mathrm{I}$ is
self-adjoint. -/
theorem proposition_1 :
    Dense (diracInteractionOp.domain : Set FockHilbert) ∧ IsSelfAdjoint diracInteractionOp :=
  ⟨dense_domain_diracInteractionOp, isSelfAdjoint_diracInteractionOp⟩

/-! ### 2. Appendix A Boson Symmetrization Reduction -/

/-- `symmetrizeFock` maps $\mathrm{Dom}(\hat H_\mathrm{I})$ into itself (`main.tex` line 2800). -/
theorem symmetrizeFock_mem_domain {ψ : FockHilbert} (hψ : ψ ∈ diracInteractionOp.domain) :
    symmetrizeFock ψ ∈ diracInteractionOp.domain := by
  rw [mem_diracInteractionOp_domain_iff] at hψ ⊢
  exact inDomainH_symmetrizeFock
    (ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV ((inDomainH_iff ψ).mp hψ).1) hψ

/-- $\hat H_\mathrm{I}$ commutes with $\hat{\mathcal{S}}$ on $\mathrm{Dom}(\hat H_\mathrm{I})$
(`main.tex` line 2800):
$\hat H_\mathrm{I} (\hat{\mathcal{S}} \psi) = \hat{\mathcal{S}} (\hat H_\mathrm{I} \psi)$. -/
theorem diracInteractionOp_symmetrizeFock (ψ : diracInteractionOp.domain) :
    (diracInteractionOp ⟨symmetrizeFock ψ.1, symmetrizeFock_mem_domain ψ.2⟩ : FockHilbert) =
      symmetrizeFock (diracInteractionOp ψ) := by
  have hψH : inDomainH ψ.1 := (mem_diracInteractionOp_domain_iff ψ.1).mp ψ.2
  have hsymH : inDomainH (symmetrizeFock ψ.1) :=
    (mem_diracInteractionOp_domain_iff _).mp (symmetrizeFock_mem_domain ψ.2)
  have hU : inDomainU ψ.1 := ((inDomainH_iff ψ.1).mp hψH).2
  have hsymU : inDomainU (symmetrizeFock ψ.1) := ((inDomainH_iff _).mp hsymH).2
  have hcomm : aOpFockKet (symmetrizeFock ψ.1) hsymU = symmetrizeFock (aOpFockKet ψ.1 hU) := by
    apply lp.ext; funext n; apply Lp.ext
    have hψ_int :=
      ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV ((inDomainH_iff ψ.1).mp hψH).1
    filter_upwards [coeFn_aOpFockKet (symmetrizeFock ψ.1) hsymU n,
      aOpFockFn_symmetrizeFock_ae hψ_int n,
      coeFn_symmetrizeSector n (aOpFockKet ψ.1 hU n),
      symmetrizeFn_congr_ae_sa (coeFn_aOpFockKet ψ.1 hU n).symm] with x h1 h2 h3 h4
    rw [symmetrizeFock_apply, h3]
    exact h1.trans (h2.trans h4)
  simpa [diracInteractionOp_apply] using hcomm

private theorem diracInteractionOp_mem_symFockSubmodule (ψ : diracInteractionOp.domain)
    (hψ : (ψ : FockHilbert) ∈ symFockSubmodule) :
    (diracInteractionOp ψ : FockHilbert) ∈ symFockSubmodule := by
  rw [mem_symFockSubmodule_iff] at hψ ⊢
  rw [← diracInteractionOp_symmetrizeFock ψ]
  exact congrArg (fun x : diracInteractionOp.domain ↦ (diracInteractionOp x : FockHilbert))
    (Subtype.ext hψ)

/-- The closed bosonic symmetric subspace `symFockSubmodule` is invariant under
$\hat H_\mathrm{I}$. -/
theorem isInvariant_symFockSubmodule : diracInteractionOp.IsInvariant symFockSubmodule :=
  LinearPMap.isInvariant_iff.mpr diracInteractionOp_mem_symFockSubmodule

/-- The orthogonal complement `symFockSubmoduleᗮ` is invariant under $\hat H_\mathrm{I}$. -/
theorem isInvariant_symFockSubmodule_orthogonal :
    diracInteractionOp.IsInvariant symFockSubmoduleᗮ := by
  rw [LinearPMap.isInvariant_iff]
  intro ψ hψ
  rw [← Submodule.starProjection_apply_eq_zero_iff, starProjection_symFockSubmodule_apply] at hψ ⊢
  rw [← diracInteractionOp_symmetrizeFock ψ]
  have hzero : (⟨symmetrizeFock ψ.1, symmetrizeFock_mem_domain ψ.2⟩ :
      diracInteractionOp.domain) = 0 := Subtype.ext hψ
  rw [hzero]
  exact LinearPMap.map_zero diracInteractionOp

/-- `symFockSubmodule` is a reducing subspace for $\hat H_\mathrm{I}$. -/
theorem isReducing_symFockSubmodule : diracInteractionOp.IsReducing symFockSubmodule :=
  LinearPMap.IsReducing.mk
    (fun {_} hx ↦ by
      rw [starProjection_symFockSubmodule_apply]
      exact symmetrizeFock_mem_domain hx)
    isInvariant_symFockSubmodule
    isInvariant_symFockSubmodule_orthogonal

/-- Restriction of $\hat H_\mathrm{I}$ to the boson-symmetrized Fock space `symFockSubmodule`
(Appendix A, `\label{app_symmetrize}`). -/
def symDiracInteractionOp : symFockSubmodule →ₗ.[ℂ] symFockSubmodule :=
  diracInteractionOp.restrict diracInteractionOp_mem_symFockSubmodule

@[simp]
theorem mem_symDiracInteractionOp_domain_iff (ψ : symFockSubmodule) :
    ψ ∈ symDiracInteractionOp.domain ↔ (ψ : FockHilbert) ∈ diracInteractionOp.domain :=
  LinearPMap.mem_restrict_domain _

theorem symDiracInteractionOp_apply (ψ : symDiracInteractionOp.domain) :
    ((symDiracInteractionOp ψ : symFockSubmodule) : FockHilbert) =
      diracInteractionOp ⟨ψ.1.1, (mem_symDiracInteractionOp_domain_iff ψ.1).mp ψ.2⟩ :=
  LinearPMap.coe_restrict_apply _ ψ

/-- The domain of the symmetrized operator `symDiracInteractionOp` is dense in
`symFockSubmodule`. -/
theorem dense_domain_symDiracInteractionOp :
    Dense (symDiracInteractionOp.domain : Set symFockSubmodule) :=
  isReducing_symFockSubmodule.dense_restrict_domain dense_domain_diracInteractionOp

/-- `symDiracInteractionOp` is formally self-adjoint (symmetric) on its domain. -/
theorem isFormalAdjoint_symDiracInteractionOp :
    symDiracInteractionOp.IsFormalAdjoint symDiracInteractionOp :=
  isFormalAdjoint_diracInteractionOp.restrict isInvariant_symFockSubmodule

/-- **Appendix A Symmetrized Self-Adjointness** (`main.tex` lines 2785–2806):
the restriction `symDiracInteractionOp` of $\hat H_\mathrm{I}$ to the boson-symmetric Fock
subspace `symFockSubmodule` is self-adjoint. -/
theorem isSelfAdjoint_symDiracInteractionOp : IsSelfAdjoint symDiracInteractionOp :=
  isReducing_symFockSubmodule.isSelfAdjoint_restrict isSelfAdjoint_diracInteractionOp

/-- **Appendix A Counterpart of Proposition 1** (`main.tex` lines 2785–2806):
`symDiracInteractionOp` is densely defined and self-adjoint on `symFockSubmodule`. -/
theorem proposition_1_symmetrized :
    Dense (symDiracInteractionOp.domain : Set symFockSubmodule) ∧
      IsSelfAdjoint symDiracInteractionOp :=
  ⟨dense_domain_symDiracInteractionOp, isSelfAdjoint_symDiracInteractionOp⟩

/-- Appendix A orthogonal-projection pairing identity (`main.tex` line 2805):
$\langle \hat{\mathcal{S}} \phi \mid \hat H_\mathrm{I} \psi \rangle =
\langle \hat{\mathcal{S}} \phi \mid \hat H_\mathrm{I} (\hat{\mathcal{S}} \psi) \rangle$
for every $\phi \in \mathbf{H}$ and $\psi \in \mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem inner_symmetrizeFock_diracInteractionOp (φ : FockHilbert)
    (ψ : diracInteractionOp.domain) :
    inner ℂ (symmetrizeFock φ) (diracInteractionOp ψ) =
      inner ℂ (symmetrizeFock φ)
        (diracInteractionOp ⟨symmetrizeFock ψ.1, symmetrizeFock_mem_domain ψ.2⟩) := by
  rw [← inner_symmetrizeFock_self_left φ (diracInteractionOp ψ),
    diracInteractionOp_symmetrizeFock ψ]

/-- Appendix A adjoint-domain characterization (`main.tex` line 2805):
$\hat{\mathcal{S}} \phi$ lies in the adjoint domain of `symDiracInteractionOp`
if and only if $\hat{\mathcal{S}} \phi \in \mathrm{Dom}(\hat H_\mathrm{I}^*)$. -/
theorem symFockSubmodule_mem_adjoint_domain_iff (φ : FockHilbert) :
    (⟨symmetrizeFock φ, (mem_symFockSubmodule_iff _).mpr (symmetrizeFock_idem φ)⟩ :
        symFockSubmodule) ∈ symDiracInteractionOp.adjoint.domain ↔
      symmetrizeFock φ ∈ diracInteractionOp.adjoint.domain := by
  have hadj_sym : symDiracInteractionOp.adjoint = symDiracInteractionOp :=
    LinearPMap.isSelfAdjoint_def.mp isSelfAdjoint_symDiracInteractionOp
  rw [hadj_sym, diracInteractionOp_adjoint_eq, mem_symDiracInteractionOp_domain_iff]

/-! ### 3. Standing Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `diracInteractionOp.domain` using a smooth compactly supported
single-photon candidate state in $W \subseteq \mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem exists_nonzero_mem_diracInteractionOp_domain :
    ∃ ψ : FockHilbert, ψ ≠ 0 ∧ ψ ∈ diracInteractionOp.domain := by
  obtain ⟨χ₁, _, R, _, hnorm, _, _, _, _, hMinus, hPlus⟩ :=
    exists_unit_norm_smooth_candidate_base 1
  let R' : ℝ := Real.exp (Real.exp (((1 : ℕ) : ℝ) + 1) * (R ^ 2 + 1) ^ (2 * 1))
  let D : Set (PhotonMomenta 2) := repairedSetD 1 R'
  let ψ : FockHilbert := mkCandidateChi 1 D (measurableSet_repairedSetD 1 R') χ₁
  have hsub : ‖ψ - ketSector 1 χ₁‖ ≤ (1 / 5 : ℝ) * ‖χ₁‖ :=
    norm_mkCandidateChi_sub_ketSector_le 1 D (measurableSet_repairedSetD 1 R') χ₁
  have htri : ‖ketSector 1 χ₁‖ ≤ ‖ψ‖ + ‖ψ - ketSector 1 χ₁‖ := by
    have h := norm_add_le ψ (ketSector 1 χ₁ - ψ)
    rw [add_sub_cancel, norm_sub_rev] at h
    exact h
  have hket : ‖ketSector 1 χ₁‖ = 1 := by rw [norm_ketSector, hnorm]
  have hpos : 0 < ‖ψ‖ := by linarith
  refine ⟨ψ, norm_ne_zero_iff.mp hpos.ne', ?_⟩
  rw [mem_diracInteractionOp_domain_iff]
  exact inDomainH_mkCandidateChi (measurableSet_repairedSetD 1 R')
    (setF_subset_repairedSetD 1 R') hMinus (hPlus R' le_rfl)

/-- Non-vacuity witness for the boson-symmetrized domain `symDiracInteractionOp.domain`
via $\hat{\mathcal{S}} \psi \in \mathbf{H}_{\mathrm{sym}} \cap \mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem exists_nonzero_mem_symDiracInteractionOp_domain :
    ∃ ψ : symFockSubmodule, ψ ≠ 0 ∧ ψ ∈ symDiracInteractionOp.domain := by
  obtain ⟨χ₀, _, R, _, hnorm, _, _, _, _, hMinus, hPlus⟩ :=
    exists_unit_norm_smooth_candidate_base 0
  let R' : ℝ := Real.exp (Real.exp (((0 : ℕ) : ℝ) + 1) * (R ^ 2 + 1) ^ (2 * 0))
  let D : Set (PhotonMomenta 1) := repairedSetD 0 R'
  let ψ₀ : FockHilbert := mkCandidateChi 0 D (measurableSet_repairedSetD 0 R') χ₀
  have hψ₀_dom : ψ₀ ∈ diracInteractionOp.domain := by
    rw [mem_diracInteractionOp_domain_iff]
    exact inDomainH_mkCandidateChi (measurableSet_repairedSetD 0 R')
      (setF_subset_repairedSetD 0 R') hMinus (hPlus R' le_rfl)
  let ψ : symFockSubmodule :=
    ⟨symmetrizeFock ψ₀, (mem_symFockSubmodule_iff _).mpr (symmetrizeFock_idem ψ₀)⟩
  have hsub : ‖ψ₀ - ketSector 0 χ₀‖ ≤ (1 / 5 : ℝ) * ‖χ₀‖ :=
    norm_mkCandidateChi_sub_ketSector_le 0 D (measurableSet_repairedSetD 0 R') χ₀
  have hsym_ket : symmetrizeFock (ketSector 0 χ₀) = ketSector 0 χ₀ := by
    apply lp.ext; funext n
    rw [symmetrizeFock_apply]
    cases n with
    | zero => rw [ketSector_apply_self, symmetrizeSector_zero_self]
    | succ k => rw [ketSector_apply_of_ne χ₀ (Nat.succ_ne_zero k), ContinuousLinearMap.map_zero]
  have hdiff : ‖symmetrizeFock ψ₀ - ketSector 0 χ₀‖ ≤ 1 / 5 := by
    calc ‖symmetrizeFock ψ₀ - ketSector 0 χ₀‖
        = ‖symmetrizeFock (ψ₀ - ketSector 0 χ₀)‖ := by
          rw [ContinuousLinearMap.map_sub, hsym_ket]
      _ ≤ ‖ψ₀ - ketSector 0 χ₀‖ := norm_symmetrizeFock_le _
      _ ≤ (1 / 5 : ℝ) * ‖χ₀‖ := hsub
      _ = 1 / 5 := by rw [hnorm, mul_one]
  have htri : ‖ketSector 0 χ₀‖ ≤ ‖symmetrizeFock ψ₀‖ + ‖symmetrizeFock ψ₀ - ketSector 0 χ₀‖ := by
    have h := norm_add_le (symmetrizeFock ψ₀) (ketSector 0 χ₀ - symmetrizeFock ψ₀)
    rw [add_sub_cancel, norm_sub_rev] at h
    exact h
  have hket : ‖ketSector 0 χ₀‖ = 1 := by rw [norm_ketSector, hnorm]
  have hpos : 0 < ‖symmetrizeFock ψ₀‖ := by linarith
  have hne : ψ ≠ 0 := by
    intro h0
    apply hpos.ne'
    have hcoe : symmetrizeFock ψ₀ = 0 := congrArg Subtype.val h0
    rw [hcoe, norm_zero]
  refine ⟨ψ, hne, ?_⟩
  rw [mem_symDiracInteractionOp_domain_iff]
  exact symmetrizeFock_mem_domain hψ₀_dom

end Papers.arxiv_2311_12870
end
end
