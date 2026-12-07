module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatjana Petek, Valery G. Romanovski,
   "Computation of Normal Forms for Systems with Many Parameters", arXiv:2305.01739,
   https://arxiv.org/abs/2305.01739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01739.DivisorClosure

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Normal Form Reconstruction, Level Rank, and Concrete Witnesses

This module formalizes normal form reconstruction `reconstructNormalForm` from generalized formal
vector fields `α ∈ 𝒜` (summing terms with `1 ≤ |L(μ)| ≤ m` for phase degree `2 ≤ |x| ≤ m + 1`,
which sharpens the paper's stated order-`m` bound to phase degree `m + 1`, consistent with
`pro_nf_k` and `\eqref{nfg35}`), its agreement with `exactPullbackSeq` up to phase degree `m + 1`,
the combinatorial rank `(\ell + s - 1).choose s` and Hadamard basis of `𝒜_s`, and concrete 2D and
unconditional `-2` witnesses for Algorithm B.

## Main declarations

- `Papers.arxiv_2305_01739.reconstructNormalForm`,
  `Papers.arxiv_2305_01739.homogComp_reconstructNormalForm_eq`,
  `Papers.arxiv_2305_01739.isNormalForm_reconstructNormalForm`,
  `Papers.arxiv_2305_01739.homogComp_reconstructNormalForm_algBRun_eq_exactPullbackSeq`: normal
  form reconstruction into `Dynamics.FormalVectorField` matching `exactPullbackSeq` up to phase
  degree `m + 1`.
- `Papers.arxiv_2305_01739.card_finsupp_degree_eq`,
  `Papers.arxiv_2305_01739.gvfLevelHadamardSubmodule`,
  `Papers.arxiv_2305_01739.gvfLevelBasis`,
  `Papers.arxiv_2305_01739.levelSubmodule_eq_sum_hadamardSMul`: combinatorial degree count
  `\binom{\ell + s - 1}{s}`, `(Fin n → F)`-basis of `𝒜_s`, and Hadamard basis expansion on `M`.
- `Papers.arxiv_2305_01739.ex_algBRun_two_witness`,
  `Papers.arxiv_2305_01739.ex_algBRun_four_nf4_errata_witness`,
  `Papers.arxiv_2305_01739.unconditional_negTwo_algBRun_witness`: concrete 2D benchmark witnesses
  at `m = 2` and `m = 4` (including `\eqref{nf4}`/`\eqref{nfg35}`) and unconditional Algorithm B
  witness outside `admissibleGVFSubalgebra`.

## Source correspondence

- `main.tex` (`arXiv:2305.01739v2`, Sections 3.2 and 4):
  - Rank of `\mathcal{U}_s^\ell` (`\eqref{Us_bas}`): `card_finsupp_degree_eq`,
    `gvfLevelHadamardSubmodule`, `gvfLevelBasis`, `levelSubmodule_eq_sum_hadamardSMul`,
    `hadamard_sum_paramTerm_eq_zero_iff_of_nonneg`.
  - Reconstruction procedure: `reconstructNormalForm`, `homogComp_reconstructNormalForm_eq`,
    `isNormalForm_reconstructNormalForm`,
    `homogComp_reconstructNormalForm_algBRun_eq_exactPullbackSeq`.
  - Benchmark example `\eqref{ex}` (`\eqref{nfg35}`, `\eqref{nf4}`): `ex_algBRun_two_witness`,
    `ex_algBRun_four_nf4_errata_witness`.

## Formalization Notes

- In `\eqref{nf4}` (`main.tex` line 1273), the trailing term of `\hat\alpha_4` omits the factor
  `a^{(1)}_{01}` (printing `- a^{(2)}_{01} (a^{(2)}_{10})^2` at nonresonant level `3` instead of
  `- a^{(1)}_{01} a^{(2)}_{01} (a^{(2)}_{10})^2` at resonant level `4`, as in `\eqref{nfg35}`),
  witnessed by `ex_algBRun_four_nf4_errata_witness`.
- In the benchmark expansions of `\hat\alpha_1` and `\hat\eta_1` (`main.tex` lines 1178, 1185),
  the trailing `[e_6^T]` term prints `a^{(1)}_{01}` instead of `a^{(2)}_{01}` (a parameter
  subscript typo).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_01739

open PaperLib

/-! ### 1. Normal form reconstruction from `α ∈ 𝒜` -/

section Reconstruction

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- Reconstructs a formal vector field in `(x, a)` from `α : GeneralizedVectorField Ltilde F` by
keeping `diagLinear (C ∘ lam)` and all parameter monomials `μ` with `1 ≤ μ.degree ≤ m` and
`1 ≤ ∑ j, paramExpMap Ltilde μ j ≤ m`. -/
def reconstructNormalForm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (m : ℕ)
    (α : GeneralizedVectorField Ltilde F) :
    Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F) :=
  Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
      (MvPowerSeries.C ∘ lam) +
    ∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) m).toFinset.filter
        (fun μ ↦ 1 ≤ μ.degree ∧ 1 ≤ ∑ j : Fin n, paramExpMap Ltilde μ j ∧
          ∑ j : Fin n, paramExpMap Ltilde μ j ≤ m),
      paramTerm Ltilde μ (coeffVec α μ)

/-- Definitional unfolding of `reconstructNormalForm`. -/
theorem reconstructNormalForm_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (m : ℕ)
    (α : GeneralizedVectorField Ltilde F) :
    reconstructNormalForm Ltilde lam m α =
      Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
          (MvPowerSeries.C ∘ lam) +
        ∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) m).toFinset.filter
            (fun μ ↦ 1 ≤ μ.degree ∧ 1 ≤ ∑ j : Fin n, paramExpMap Ltilde μ j ∧
              ∑ j : Fin n, paramExpMap Ltilde μ j ≤ m),
          paramTerm Ltilde μ (coeffVec α μ) := rfl

/-- When `α ∈ admissibleGVFSubalgebra Ltilde`, `reconstructNormalForm Ltilde lam m α` belongs to
`M` (`MemParamField Ltilde`). -/
theorem reconstructNormalForm_mem_paramField (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → F) (m : ℕ) {α : GeneralizedVectorField Ltilde F}
    (hα : α ∈ admissibleGVFSubalgebra (F := F) Ltilde) :
    MemParamField Ltilde (reconstructNormalForm Ltilde lam m α) := by
  refine (memParamField_diagLinear Ltilde lam).add (memParamField_sum Ltilde _ _ fun μ _ ↦ ?_)
  by_cases h0 : coeffVec α μ = 0
  · rw [h0, paramTerm_zero_right]; exact memParamField_zero Ltilde
  · exact memParamField_paramTerm (coeffVec α μ) (hα μ h0).1

/-- When every row sum of `Ltilde` is at least `1`, `α ∈ admissibleGVFSubalgebra Ltilde`, and
`gvfLevelProj Ltilde 0 α = monomial 0 lam`, `reconstructNormalForm Ltilde lam m α` agrees with
`(toParamFieldEquiv Ltilde α).1` on every homogeneous component `homogComp k` (`k ≤ m + 1`). -/
theorem homogComp_reconstructNormalForm_eq {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (lam : Fin n → F) (m : ℕ)
    (α : admissibleGVFSubalgebra (F := F) Ltilde)
    (hα0 : gvfLevelProj Ltilde 0 α.1 = monomial 0 lam)
    {k : ℕ} (hkm : k ≤ m + 1) :
    Dynamics.FormalVectorField.homogComp k (reconstructNormalForm Ltilde lam m α.1) =
      Dynamics.FormalVectorField.homogComp k (toParamFieldEquiv (F := F) Ltilde α).1 := by
  let S := (Finsupp.finite_of_degree_le (σ := Fin ℓ) m).toFinset.filter
    (fun μ ↦ 1 ≤ μ.degree ∧ 1 ≤ ∑ j : Fin n, paramExpMap Ltilde μ j ∧
      ∑ j : Fin n, paramExpMap Ltilde μ j ≤ m)
  have hS_deg : ∀ μ ∈ S, 2 ≤ (∑ j : Fin n, paramExpMap Ltilde μ j) + 1 := fun μ hμ ↦ by
    have hmem := (Finset.mem_filter.mp hμ).2
    omega
  have hS_homog : ∀ (j : Fin n) (d : Fin n →₀ ℕ) (ν : Fin ℓ →₀ ℕ), d.degree ≤ 1 →
      ∀ μ ∈ S, MvPowerSeries.coeff ν
        (Dynamics.FormalVectorField.coeff j d (paramTerm Ltilde μ (coeffVec α.1 μ))) = 0 := by
    intro j d ν hd1 μ hμ
    rw [coeff_coeff_paramTerm]
    split_ifs with hcond
    · exfalso
      have hsd := degree_eq_sum_paramExpMap_add_one (natCast_shiftNatExp_eq hcond.1)
      rw [← hcond.2.1] at hsd
      have h2 := hS_deg μ hμ
      omega
    · rfl
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
    refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun ν ↦ ?_
    rw [Dynamics.FormalVectorField.coeff_homogComp, Dynamics.FormalVectorField.coeff_homogComp]
    split_ifs with hd0
    · rw [reconstructNormalForm_def, Dynamics.FormalVectorField.coeff_add, map_add,
        Dynamics.FormalVectorField.coeff_sum, map_sum]
      have hdiag : Dynamics.FormalVectorField.coeff j d
          (Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
            (MvPowerSeries.C ∘ lam)) = 0 :=
        Dynamics.FormalVectorField.mem_homogSubmodule_iff_coeff.mp
          (Dynamics.FormalVectorField.diagLinear_mem_homogSubmodule_one _) j d (by omega)
      have hv0 : Dynamics.FormalVectorField.coeff j d
          (toParamFieldEquiv (F := F) Ltilde α).1 = 0 :=
        Dynamics.FormalVectorField.mem_vanishingSubmodule_iff_coeff.mp
          (mem_vanishingSubmodule_one_of_memParamField (toParamFieldEquiv (F := F) Ltilde α).2)
          j d (by omega)
      rw [hdiag, hv0, map_zero, zero_add]
      exact Finset.sum_eq_zero fun μ hμ ↦ hS_homog j d ν (by omega) μ hμ
    · rfl
  · subst hk1
    have h0' : levelProj Ltilde 0 (toParamFieldEquiv (F := F) Ltilde α) =
        ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
          (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩ := by
      have hp := levelProj_toParamFieldEquiv (F := F) Ltilde 0 α
      rw [hp]; apply Subtype.ext; rw [coe_toParamFieldEquiv]
      change toParamField Ltilde (gvfLevelProj Ltilde 0 α.1) = _
      rw [hα0]
      have hm := toParamFieldEquiv_monomial (F := F) (Ltilde := Ltilde) (μ := 0) (θ := lam)
        ((paramExpMap_zero Ltilde).symm ▸ zero_mem_admissibleTargetSet Ltilde)
        fun i hi _ _ ↦ by simp at hi
      rw [coe_toParamFieldEquiv] at hm
      exact hm.trans (diagLinear_eq_paramTerm Ltilde lam).symm
    rw [homogComp_one_of_levelProj_zero hsum h0', reconstructNormalForm_def,
      Dynamics.FormalVectorField.homogComp_add,
      Dynamics.FormalVectorField.homogComp_diagLinear_one]
    have hsum0 : Dynamics.FormalVectorField.homogComp 1
        (∑ μ ∈ S, paramTerm Ltilde μ (coeffVec α.1 μ)) = 0 := by
      refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun ν ↦ ?_
      rw [Dynamics.FormalVectorField.coeff_homogComp, Dynamics.FormalVectorField.coeff_zero,
        map_zero]
      split_ifs with hd1
      · rw [Dynamics.FormalVectorField.coeff_sum, map_sum]
        exact Finset.sum_eq_zero fun μ hμ ↦ hS_homog j d ν (by omega) μ hμ
      · rfl
    rw [hsum0, add_zero]
  · refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun ν ↦ ?_
    rw [Dynamics.FormalVectorField.coeff_homogComp, Dynamics.FormalVectorField.coeff_homogComp]
    split_ifs with hdk
    · rw [reconstructNormalForm_def, Dynamics.FormalVectorField.coeff_add, map_add,
        Dynamics.FormalVectorField.mem_homogSubmodule_iff_coeff.mp
          (Dynamics.FormalVectorField.diagLinear_mem_homogSubmodule_one _) j d (by omega),
        map_zero, zero_add, Dynamics.FormalVectorField.coeff_sum, map_sum,
        coeff_eq_paramVecCoeff (toParamFieldEquiv (F := F) Ltilde α).2,
        paramVecCoeff_toParamFieldEquiv]
      by_cases hshift : (fun i : Fin n ↦ (d i : ℤ)) = shiftExp j (paramExpMap Ltilde ν)
      · rw [ite_eq_left hshift]
        have hsd := degree_eq_sum_paramExpMap_add_one (congrFun hshift)
        have h1 : 1 ≤ ν.degree := ne_zero_of_shiftExp_deg_two_le (by omega) hshift
        have hle := degree_le_sum_paramExpMap hsum ν
        have hνm : ν.degree ≤ m := by omega
        have hmemS : ν ∈ S := Finset.mem_filter.mpr
          ⟨(Finsupp.finite_of_degree_le (σ := Fin ℓ) m).mem_toFinset.mpr hνm,
            h1, by omega, by omega⟩
        rw [Finset.sum_eq_single ν]
        · have hnn := shiftExp_nonneg_of_eq (congrFun hshift)
          rw [coeff_coeff_paramTerm,
            ite_eq_left ⟨hnn, (shiftNatExp_eq_iff hnn d).mpr (congrFun hshift), rfl⟩]
        · intro μ _ hμν
          rw [coeff_coeff_paramTerm, ite_eq_right fun h ↦ hμν h.2.2.symm]
        · intro hn; exact absurd hmemS hn
      · rw [ite_eq_right hshift]
        refine Finset.sum_eq_zero fun μ _ ↦ ?_
        rw [coeff_coeff_paramTerm, ite_eq_right]
        rintro ⟨hnn, rfl, rfl⟩
        exact hshift (funext (natCast_shiftNatExp_eq hnn))
    · rfl

/-- If `IsGVFLevelNormalFormUpTo Ltilde lam m α`, then `reconstructNormalForm Ltilde lam m α` is
in Poincaré–Dulac normal form at every degree `≥ 2`. -/
theorem isNormalForm_reconstructNormalForm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (m : ℕ) {α : GeneralizedVectorField Ltilde F}
    (hnf : IsGVFLevelNormalFormUpTo Ltilde lam m α) :
    Dynamics.FormalVectorField.IsNormalForm (MvPowerSeries.C (σ := Fin ℓ) ∘ lam)
      (reconstructNormalForm Ltilde lam m α) := by
  intro j d hd2 hnr
  refine MvPowerSeries.ext fun ν ↦ ?_
  rw [reconstructNormalForm_def, Dynamics.FormalVectorField.coeff_add, map_add,
    Dynamics.FormalVectorField.mem_homogSubmodule_iff_coeff.mp
      (Dynamics.FormalVectorField.diagLinear_mem_homogSubmodule_one _) j d (by omega),
    map_zero, zero_add, Dynamics.FormalVectorField.coeff_sum, map_sum]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  have hmem := Finset.mem_filter.mp hμ
  have hμm : μ.degree ≤ m :=
    (Finsupp.finite_of_degree_le (σ := Fin ℓ) m).mem_toFinset.mp hmem.1
  rw [coeff_coeff_paramTerm]
  split_ifs with hcond
  · have hshift : ∀ i : Fin n, (d i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i := by
      rw [hcond.2.1]; exact natCast_shiftNatExp_eq hcond.1
    have hnp : ¬ IsParamResonant Ltilde lam μ :=
      (isResonant_shiftExp_iff Ltilde lam μ j d hshift).not.mp hnr
    exact congrFun (hnf μ hmem.2.1 hμm hnp) j
  · rfl

/-- If `IsGVFLevelNormalFormUpTo Ltilde lam m α`, then `reconstructNormalForm Ltilde lam m α` is
in Poincaré–Dulac normal form up to phase degree `m + 1`. -/
theorem isNormalFormUpTo_reconstructNormalForm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → F) (m : ℕ) {α : GeneralizedVectorField Ltilde F}
    (hnf : IsGVFLevelNormalFormUpTo Ltilde lam m α) :
    Dynamics.FormalVectorField.IsNormalFormUpTo (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) (m + 1)
      (reconstructNormalForm Ltilde lam m α) :=
  (Dynamics.FormalVectorField.isNormalForm_iff_forall_isNormalFormUpTo _ _).mp
    (isNormalForm_reconstructNormalForm Ltilde lam m hnf) (m + 1)

section ReconstructionAlgB

variable {K : Type*} [Field K] [CharZero K]

/-- Reconstructing from `algBRun Ltilde lam m α.1` agrees with `exactPullbackSeq` on every
homogeneous component `homogComp k` (`k ≤ m + 1`). -/
theorem homogComp_reconstructNormalForm_algBRun_eq_exactPullbackSeq
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j)
    (lam : Fin n → K) (m : ℕ) (α : admissibleGVFSubalgebra (F := K) Ltilde)
    (hα0 : gvfLevelProj Ltilde 0 α.1 = monomial 0 lam) {k : ℕ} (hkm : k ≤ m + 1) :
    Dynamics.FormalVectorField.homogComp k
        (reconstructNormalForm Ltilde lam m (algBRun Ltilde lam m α.1)) =
      Dynamics.FormalVectorField.homogComp k
        (exactPullbackSeq Ltilde lam hsum m (toParamFieldEquiv (F := K) Ltilde α)).1 := by
  let β : admissibleGVFSubalgebra (F := K) Ltilde :=
    ⟨algBRun Ltilde lam m α.1, algBRun_mem_admissible Ltilde lam m α.2⟩
  have hβ0 : gvfLevelProj Ltilde 0 β.1 = monomial 0 lam :=
    (gvfLevelProj_zero_algBRun Ltilde lam m α.1).trans hα0
  rw [homogComp_reconstructNormalForm_eq hsum lam m β hβ0 hkm, toParamFieldEquiv_algBRun]
  have hvan : (algARun Ltilde lam m (toParamFieldEquiv (F := K) Ltilde α) -
      exactPullbackSeq Ltilde lam hsum m (toParamFieldEquiv (F := K) Ltilde α)).1 ∈
        Dynamics.FormalVectorField.vanishingSubmodule (Fin n) (MvPowerSeries (Fin ℓ) K)
          (m + 2) :=
    mem_vanishingSubmodule_succ_of_mem_levelGeSubmodule hsum
      (algARun_sub_exactPullbackSeq_mem_levelGeSubmodule Ltilde lam hsum m _)
  have hzero := Dynamics.FormalVectorField.homogComp_eq_zero_of_mem_vanishingSubmodule
    (by omega : k < m + 2) hvan
  rwa [Submodule.coe_sub, Dynamics.FormalVectorField.homogComp_sub, sub_eq_zero] at hzero

/-- Reconstructing from `algBRun Ltilde lam m α` yields a formal vector field in Poincaré–Dulac
normal form whenever `gvfLevelProj Ltilde 0 α = monomial 0 lam`. -/
theorem isNormalForm_reconstructNormalForm_algBRun (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (m : ℕ) (α : GeneralizedVectorField Ltilde K)
    (hα0 : gvfLevelProj Ltilde 0 α = monomial 0 lam) :
    Dynamics.FormalVectorField.IsNormalForm (MvPowerSeries.C (σ := Fin ℓ) ∘ lam)
      (reconstructNormalForm Ltilde lam m (algBRun Ltilde lam m α)) :=
  isNormalForm_reconstructNormalForm Ltilde lam m
    (isGVFLevelNormalFormUpTo_algBRun Ltilde lam m α hα0)

end ReconstructionAlgB

end Reconstruction

/-! ### 2. Level-`s` rank `(ℓ + s - 1).choose s` and Hadamard basis -/

section LevelRankAndBasis

/-- The number of parameter multi-indices `μ : Fin ℓ →₀ ℕ` of degree `s` equals
`(ℓ + s - 1).choose s`. -/
theorem card_finsupp_degree_eq (ℓ s : ℕ) :
    ((Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
        (fun μ ↦ μ.degree = s)).card = (ℓ + s - 1).choose s := by
  let S := (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter (fun μ ↦ μ.degree = s)
  let e : S ≃ Sym (Fin ℓ) s :=
    { toFun := fun μ ↦ (Sym.equivNatSum (Fin ℓ) s).symm ⟨μ.1, (Finset.mem_filter.mp μ.2).2⟩
      invFun := fun σ ↦
        ⟨(Sym.equivNatSum (Fin ℓ) s σ).1, Finset.mem_filter.mpr
          ⟨(Finsupp.finite_of_degree_le (σ := Fin ℓ) s).mem_toFinset.mpr
            (le_of_eq (Sym.equivNatSum (Fin ℓ) s σ).2), (Sym.equivNatSum (Fin ℓ) s σ).2⟩⟩
      left_inv := fun μ ↦ by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val ((Sym.equivNatSum (Fin ℓ) s).apply_symm_apply
          ⟨μ.1, (Finset.mem_filter.mp μ.2).2⟩)
      right_inv := fun σ ↦ (Sym.equivNatSum (Fin ℓ) s).symm_apply_apply σ }
  rw [← Fintype.card_coe S, Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin]

section HadamardBasis

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- The `(Fin n → F)`-submodule `𝒜_s` of generalized formal vector fields of parameter level `s`
under the componentwise Hadamard action. -/
def gvfLevelHadamardSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    Submodule (Fin n → F) (GeneralizedVectorField Ltilde F) where
  carrier := (gvfLevelSubmodule (F := F) Ltilde s : Set (GeneralizedVectorField Ltilde F))
  zero_mem' := (gvfLevelSubmodule (F := F) Ltilde s).zero_mem
  add_mem' hθ hφ := (gvfLevelSubmodule (F := F) Ltilde s).add_mem hθ hφ
  smul_mem' φ _ hθ := gvfHadamardSMul_mem_gvfLevelSubmodule φ hθ

/-- Membership in `gvfLevelHadamardSubmodule` coincides with membership in `gvfLevelSubmodule`. -/
@[simp, grind =] theorem mem_gvfLevelHadamardSubmodule_iff
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) (θ : GeneralizedVectorField Ltilde F) :
    θ ∈ gvfLevelHadamardSubmodule (F := F) Ltilde s ↔
      θ ∈ gvfLevelSubmodule (F := F) Ltilde s := Iff.rfl

/-- Canonical `(Fin n → F)`-basis of `𝒜_s` formed by the monomial fields `(1 ⊙ a^μ)` with
`μ.degree = s`. -/
def gvfLevelBasis (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    Module.Basis ↥((Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
        (fun μ ↦ μ.degree = s))
      (Fin n → F) (gvfLevelHadamardSubmodule (F := F) Ltilde s) :=
  Module.Basis.mk
    (v := fun μ ↦ ⟨monomial μ.1 (fun _ ↦ 1),
      monomial_mem_gvfLevelSubmodule (Finset.mem_filter.mp μ.2).2 _⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc μ
      have hc0 := congrArg (fun w : gvfLevelHadamardSubmodule (F := F) Ltilde s ↦
        coeffVec w.1 μ.1) hc
      rw [ZeroMemClass.coe_zero, coeffVec_zero] at hc0
      have hsum : (∑ ν, c ν • (⟨monomial ν.1 (fun _ ↦ 1),
            monomial_mem_gvfLevelSubmodule (Finset.mem_filter.mp ν.2).2 _⟩ :
              gvfLevelHadamardSubmodule (F := F) Ltilde s)).1 =
          ∑ ν, monomial (Ltilde := Ltilde) ν.1 (c ν) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        change gvfHadamardSMul (c ν) (monomial ν.1 (1 : Fin n → F)) = _
        rw [gvfHadamardSMul_monomial, mul_one]
      rw [hsum, coeffVec_sum, Finset.sum_eq_single μ] at hc0
      · simpa using hc0
      · intro ν _ hνμ
        exact coeffVec_monomial_of_ne (fun h ↦ hνμ (Subtype.ext h.symm)) _
      · intro hn; exact absurd (Finset.mem_univ μ) hn)
    (by
      intro ⟨θ, hθ⟩ _
      have hexp := eq_sum_monomial_of_mem_gvfLevelSubmodule hθ
      let S := (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter (fun μ ↦ μ.degree = s)
      have hmem : (⟨θ, hθ⟩ : gvfLevelHadamardSubmodule (F := F) Ltilde s) =
          ∑ μ : ↥S, coeffVec θ μ.1 • (⟨monomial μ.1 (fun _ ↦ 1),
            monomial_mem_gvfLevelSubmodule (Finset.mem_filter.mp μ.2).2 _⟩ :
              gvfLevelHadamardSubmodule (F := F) Ltilde s) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        change θ = _
        nth_rw 1 [hexp]
        rw [← S.sum_coe_sort fun μ ↦ monomial μ (coeffVec θ μ)]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        change monomial μ.1 (coeffVec θ μ.1) = gvfHadamardSMul (coeffVec θ μ.1) (monomial μ.1 1)
        rw [gvfHadamardSMul_monomial, mul_one]
      rw [hmem]
      exact Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩))

/-- The `(Fin n → F)`-module rank of `gvfLevelHadamardSubmodule Ltilde s` equals
`(ℓ + s - 1).choose s` whenever `F` is nontrivial and `0 < n`. -/
theorem finrank_gvfLevelHadamardSubmodule [Nontrivial F] (hn : 0 < n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    Module.finrank (Fin n → F) (gvfLevelHadamardSubmodule (F := F) Ltilde s) =
      (ℓ + s - 1).choose s := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Module.finrank_eq_card_basis (gvfLevelBasis (F := F) Ltilde s), Fintype.card_coe,
    card_finsupp_degree_eq]

theorem paramExpMap_mem_admissibleTargetSet_of_nonneg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hnonneg : ∀ q j, 0 ≤ Ltilde q j) (μ : Fin ℓ →₀ ℕ) :
    paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde := by
  have hge : ∀ j : Fin n, 0 ≤ paramExpMap Ltilde μ j := fun j ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (Int.natCast_nonneg _) (hnonneg q j)
  refine ⟨fun j ↦ le_trans (by decide) (hge j), Finset.sum_nonneg fun j _ ↦ hge j, ⟨μ, rfl⟩, ?_⟩
  intro i _ hi _
  have := hge i
  omega

/-- Every `v ∈ levelSubmodule Ltilde s` expands as a Hadamard sum of the `paramTerm Ltilde μ 1`
elements (`μ.degree = s`) over the degree-`s` index set of cardinality `(ℓ + s - 1).choose s`. -/
theorem levelSubmodule_eq_sum_hadamardSMul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    {v : paramFieldLieSubalgebra (F := F) Ltilde} (hv : v ∈ levelSubmodule Ltilde s) :
    v.1 = ∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
        (fun μ ↦ μ.degree = s),
      hadamardSMul (paramVecCoeff Ltilde v.1 μ) (paramTerm Ltilde μ (fun _ ↦ 1)) := by
  nth_rw 1 [eq_sum_paramTerm_of_mem_levelSubmodule hv]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hadamardSMul_paramTerm]
  change paramTerm Ltilde μ (paramVecCoeff Ltilde v.1 μ) =
    paramTerm Ltilde μ (paramVecCoeff Ltilde v.1 μ * 1)
  rw [mul_one]

/-- When `Ltilde` has nonnegative entries, the `paramTerm Ltilde μ 1` (`μ.degree = s`) belong to
`levelSubmodule Ltilde s` and are Hadamard `(Fin n → F)`-linearly independent, giving a free
rank `(ℓ + s - 1).choose s` module correspondence with `gvfLevelBasis`. -/
theorem hadamard_sum_paramTerm_eq_zero_iff_of_nonneg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hnonneg : ∀ q j, 0 ≤ Ltilde q j) (s : ℕ) (c : (Fin ℓ →₀ ℕ) → Fin n → F) :
    (∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
        (fun μ ↦ μ.degree = s),
      hadamardSMul (c μ) (paramTerm Ltilde μ (fun _ ↦ 1))) = 0 ↔
      ∀ μ, μ.degree = s → c μ = 0 := by
  let S := (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter (fun μ ↦ μ.degree = s)
  refine ⟨fun h μ hμ ↦ ?_, fun h ↦ Finset.sum_eq_zero fun μ hμ ↦ ?_⟩
  · have hc := congrArg (fun w ↦ paramVecCoeff Ltilde w μ) h
    rw [paramVecCoeff_sum, paramVecCoeff_zero] at hc
    have hmem : μ ∈ S := Finset.mem_filter.mpr
      ⟨(Finsupp.finite_of_degree_le (σ := Fin ℓ) s).mem_toFinset.mpr (le_of_eq hμ), hμ⟩
    rw [Finset.sum_eq_single μ] at hc
    · rw [hadamardSMul_paramTerm, paramVecCoeff_paramTerm
        (paramExpMap_mem_admissibleTargetSet_of_nonneg hnonneg μ)
        (fun i hi _ _ ↦ by
          have hge : 0 ≤ paramExpMap Ltilde μ i := Finset.sum_nonneg fun q _ ↦
            mul_nonneg (Int.natCast_nonneg _) (hnonneg q i)
          omega), ite_eq_left rfl] at hc
      change c μ * 1 = 0 at hc
      rwa [mul_one] at hc
    · intro ν _ hνμ
      rw [hadamardSMul_paramTerm, paramVecCoeff_paramTerm
        (paramExpMap_mem_admissibleTargetSet_of_nonneg hnonneg ν)
        (fun i hi _ _ ↦ by
          have hge : 0 ≤ paramExpMap Ltilde ν i := Finset.sum_nonneg fun q _ ↦
            mul_nonneg (Int.natCast_nonneg _) (hnonneg q i)
          omega), ite_eq_right hνμ.symm]
    · intro hn; exact absurd hmem hn
  · rw [h μ (Finset.mem_filter.mp hμ).2, zero_hadamardSMul]

end HadamardBasis

/-! ### 3. Concrete 2D benchmark and unconditional `-2` witnesses -/

section ConcreteWitnesses

/-- Concrete 2D benchmark verification of Algorithm B on `LtildeEx`, `lamEx = ![1, -1]` at `m = 2`:
`algBRun` produces normal form up to level `2`, computes the exact resonant coefficient `![-1, 0]`
at `e_0 + e_1`, and `reconstructNormalForm` agrees with `exactPullbackSeq` up to degree `3`. -/
theorem ex_algBRun_two_witness :
    let lamEx : Fin 2 → ℚ := ![1, -1]
    let αEx := gvfParamSystem (F := ℚ) eqIdxEx LtildeEx lamEx
    let res2 := algBRun LtildeEx lamEx 2 αEx
    let κ : Fin 6 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    IsGVFLevelNormalFormUpTo LtildeEx lamEx 2 res2 ∧
      coeffVec res2 κ = ![-1, 0] ∧
      (∀ k ≤ 3, Dynamics.FormalVectorField.homogComp k
          (reconstructNormalForm LtildeEx lamEx 2 res2) =
        Dynamics.FormalVectorField.homogComp k
          (exactPullbackSeq LtildeEx lamEx ex_row_sums_ge_one 2
            (paramSystemVectorField eqIdxEx LtildeEx isParamExponents_ex lamEx)).1) ∧
      Dynamics.FormalVectorField.IsNormalForm (MvPowerSeries.C (σ := Fin 6) ∘ lamEx)
        (reconstructNormalForm LtildeEx lamEx 2 res2) := by
  intro lamEx αEx res2 κ
  have hα0 : gvfLevelProj LtildeEx 0 αEx = monomial 0 lamEx :=
    gvfLevelProj_zero_gvfParamSystem eqIdxEx LtildeEx lamEx
  have hnf2 := isGVFLevelNormalFormUpTo_algBRun LtildeEx lamEx 2 αEx hα0
  let αSub : admissibleGVFSubalgebra (F := ℚ) LtildeEx :=
    ⟨αEx, gvfParamSystem_mem_admissible eqIdxEx LtildeEx isParamExponents_ex lamEx⟩
  have hT := toParamFieldEquiv_algBRun LtildeEx lamEx 2 αSub
  rw [toParamFieldEquiv_gvfParamSystem eqIdxEx LtildeEx isParamExponents_ex lamEx] at hT
  have hA := ex_algARun_two_witness
  dsimp only at hA
  have hcoeff : coeffVec res2 κ = ![-1, 0] := by
    have h1 := paramVecCoeff_toParamFieldEquiv (F := ℚ) LtildeEx
      ⟨res2, algBRun_mem_admissible LtildeEx lamEx 2 αSub.2⟩ κ
    rw [hT] at h1
    exact h1.symm.trans hA.2.2.2
  have hrec : ∀ k ≤ 3, Dynamics.FormalVectorField.homogComp k
        (reconstructNormalForm LtildeEx lamEx 2 res2) =
      Dynamics.FormalVectorField.homogComp k
        (exactPullbackSeq LtildeEx lamEx ex_row_sums_ge_one 2
          (paramSystemVectorField eqIdxEx LtildeEx isParamExponents_ex lamEx)).1 := by
    intro k hk
    have he := homogComp_reconstructNormalForm_algBRun_eq_exactPullbackSeq ex_row_sums_ge_one
      lamEx 2 αSub hα0 hk
    rwa [toParamFieldEquiv_gvfParamSystem eqIdxEx LtildeEx isParamExponents_ex lamEx] at he
  exact ⟨hnf2, hcoeff, hrec, isNormalForm_reconstructNormalForm_algBRun LtildeEx lamEx 2 αEx hα0⟩

/-- Unconditional Algorithm B witness outside `admissibleGVFSubalgebra`: for
`Ltilde = Matrix.of ![![-2, 4]]`, `lam = ![1, 2]`,
`α = monomial 0 lam + monomial (single 0 1) ![1, 1]` lies outside `admissibleGVFSubalgebra`, yet
`algBRun Ltilde lam 2 α` is in normal form up to level `2`. -/
theorem unconditional_negTwo_algBRun_witness :
    let Ltilde : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![-2, 4]]
    let lam : Fin 2 → ℚ := ![1, 2]
    let α : GeneralizedVectorField Ltilde ℚ :=
      monomial 0 lam + monomial (Finsupp.single 0 1) ![1, 1]
    α ∉ admissibleGVFSubalgebra (F := ℚ) Ltilde ∧
      gvfLevelProj Ltilde 0 α = monomial 0 lam ∧
      IsGVFLevelNormalFormUpTo Ltilde lam 2 (algBRun Ltilde lam 2 α) := by
  intro Ltilde lam α
  have hnot : α ∉ admissibleGVFSubalgebra (F := ℚ) Ltilde := by
    intro hadm
    have hne : coeffVec α (Finsupp.single 0 1) ≠ 0 := by
      intro h0
      have hval := congrFun h0 0
      simp only [α, coeffVec_add, coeffVec_monomial, Pi.add_apply, Pi.zero_apply] at hval
      simp at hval
    have hge := (hadm (Finsupp.single 0 1) hne).1.1 0
    simp only [paramExpMap_single, Ltilde, Matrix.of_apply, Matrix.cons_val_zero] at hge
    norm_num at hge
  have hα0 : gvfLevelProj Ltilde 0 α = monomial 0 lam := by
    rw [map_add, gvfLevelProj_eq_self_of_mem (monomial_mem_gvfLevelSubmodule (by simp) _),
      gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne 0 1 (by decide)
        (monomial_mem_gvfLevelSubmodule (by simp) _), add_zero]
  exact ⟨hnot, hα0, isGVFLevelNormalFormUpTo_algBRun Ltilde lam 2 α hα0⟩

private lemma gvfTruncLe_monomial {F : Type*} [Semiring F] {ℓ n : ℕ}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (κ μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    gvfTruncLe κ (monomial (Ltilde := Ltilde) μ θ) = if μ ≤ κ then monomial μ θ else 0 := by
  refine ext_coeffVec fun ν ↦ ?_
  rw [coeffVec_gvfTruncLe]
  by_cases h : ν = μ
  · subst h; split_ifs <;> simp
  · split_ifs <;> simp [h]

/-- Concrete 2D benchmark witness at `m = 4` verifying the `\eqref{nf4}` erratum (`\eqref{ex}`):
the nonresonant level-`3` exponent `2 • single 4 1 + single 5 1` (`-a^{(2)}_{01}(a^{(2)}_{10})^2`
printed in `\eqref{nf4}`) vanishes in `algBRun LtildeEx lamEx 4 αEx`, whereas the resonant level-`4`
exponent `single 1 1 + 2 • single 4 1 + single 5 1` (`-a^{(1)}_{01}a^{(2)}_{01}(a^{(2)}_{10})^2`
in `\eqref{nfg35}`) has exact coefficient `![0, -1]`. -/
theorem ex_algBRun_four_nf4_errata_witness :
    let lamEx : Fin 2 → ℚ := ![1, -1]
    let αEx := gvfParamSystem (F := ℚ) eqIdxEx LtildeEx lamEx
    let res4 := algBRun LtildeEx lamEx 4 αEx
    let μ3 : Fin 6 →₀ ℕ := 2 • Finsupp.single 4 1 + Finsupp.single 5 1
    let κ : Fin 6 →₀ ℕ := Finsupp.single 1 1 + 2 • Finsupp.single 4 1 + Finsupp.single 5 1
    coeffVec res4 μ3 = 0 ∧
      IsParamResonant LtildeEx lamEx κ ∧
      coeffVec res4 κ = ![0, -1] := by
  intro lamEx αEx res4 μ3 κ
  have hL : ∀ μ : Fin 6 →₀ ℕ,
      paramExpMap LtildeEx μ =
        ![((μ 0 : ℤ) - μ 2 + μ 4), (μ 1 + 3 * μ 2 + 2 * μ 3 + μ 5)] := fun μ ↦ by
    ext j; fin_cases j <;>
      simp [paramExpMap_apply, Fin.sum_univ_six, LtildeEx_apply] <;> ring
  have hα0 : gvfLevelProj LtildeEx 0 αEx = monomial 0 lamEx :=
    gvfLevelProj_zero_gvfParamSystem eqIdxEx LtildeEx lamEx
  have hnf4 := isGVFLevelNormalFormUpTo_algBRun LtildeEx lamEx 4 αEx hα0
  have hμ3 : coeffVec res4 μ3 = 0 := by
    have hdeg : μ3.degree = 3 := by simp [μ3]
    have hnr : ¬ IsParamResonant LtildeEx lamEx μ3 := by
      rw [isParamResonant_def, hL]; simp [μ3, lamEx]; norm_num
    exact hnf4 μ3 (by omega) (by omega) hnr
  have hκres : IsParamResonant LtildeEx lamEx κ := by
    rw [isParamResonant_def, hL]; simp [κ, lamEx]
  set e1 : Fin 6 →₀ ℕ := Finsupp.single 1 1
  set e4 : Fin 6 →₀ ℕ := Finsupp.single 4 1
  set e5 : Fin 6 →₀ ℕ := Finsupp.single 5 1
  have he1_le : e1 ≤ κ := Finsupp.le_def.mpr fun q ↦ by fin_cases q <;> simp [e1, κ]
  have he4_le : e4 ≤ κ := Finsupp.le_def.mpr fun q ↦ by fin_cases q <;> simp [e4, κ]
  have he5_le : e5 ≤ κ := Finsupp.le_def.mpr fun q ↦ by fin_cases q <;> simp [e5, κ]
  have hn0 : ¬ (Finsupp.single (0 : Fin 6) 1 ≤ κ) := fun h ↦ by
    have := Finsupp.le_def.mp h 0; simp [κ] at this
  have hn2 : ¬ (Finsupp.single (2 : Fin 6) 1 ≤ κ) := fun h ↦ by
    have := Finsupp.le_def.mp h 2; simp [κ] at this
  have hn3 : ¬ (Finsupp.single (3 : Fin 6) 1 ≤ κ) := fun h ↦ by
    have := Finsupp.le_def.mp h 3; simp [κ] at this
  set β1 : GeneralizedVectorField LtildeEx ℚ :=
    monomial e1 ![1, 0] + monomial e4 ![0, 1] + monomial e5 ![0, 1]
  set h1 : GeneralizedVectorField LtildeEx ℚ :=
    monomial e1 ![-1, 0] + monomial e4 ![0, 1] + monomial e5 ![0, -1]
  set β : GeneralizedVectorField LtildeEx ℚ := gvfTruncLe κ αEx
  have hβ1_mem : β1 ∈ gvfLevelSubmodule (F := ℚ) LtildeEx 1 :=
    (gvfLevelSubmodule LtildeEx 1).add_mem
      ((gvfLevelSubmodule LtildeEx 1).add_mem
        (monomial_mem_gvfLevelSubmodule (by simp [e1]) _)
        (monomial_mem_gvfLevelSubmodule (by simp [e4]) _))
      (monomial_mem_gvfLevelSubmodule (by simp [e5]) _)
  have hβ_eq : β = monomial 0 lamEx + β1 := by
    change gvfTruncLe κ (gvfParamSystem eqIdxEx LtildeEx lamEx) = _
    rw [gvfParamSystem_def, gvfTruncLe_add, gvfTruncLe_sum,
      Fin.sum_univ_six, gvfTruncLe_monomial, ite_eq_left zero_le]
    simp only [gvfTruncLe_monomial, ite_eq_right hn0, ite_eq_right hn2, ite_eq_right hn3]
    rw [ite_eq_left he1_le, ite_eq_left he4_le, ite_eq_left he5_le]
    have hp1 : Pi.single (eqIdxEx 1) (1 : ℚ) = ![1, 0] := by
      ext j; fin_cases j <;> simp [eqIdxEx_apply]
    have hp4 : Pi.single (eqIdxEx 4) (1 : ℚ) = ![0, 1] := by
      ext j; fin_cases j <;> simp [eqIdxEx_apply]
    have hp5 : Pi.single (eqIdxEx 5) (1 : ℚ) = ![0, 1] := by
      ext j; fin_cases j <;> simp [eqIdxEx_apply]
    rw [hp1, hp4, hp5]
    change monomial 0 lamEx + (0 + monomial e1 ![1, 0] + 0 + 0 + monomial e4 ![0, 1] +
        monomial e5 ![0, 1]) =
      monomial 0 lamEx + (monomial e1 ![1, 0] + monomial e4 ![0, 1] + monomial e5 ![0, 1])
    abel
  have hβ0 : gvfLevelProj LtildeEx 0 β = monomial 0 lamEx := by
    rw [hβ_eq, map_add, gvfLevelProj_eq_self_of_mem (monomial_mem_gvfLevelSubmodule (by simp) _),
      gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne 0 1 (by decide) hβ1_mem, add_zero]
  have hβ1 : gvfLevelProj LtildeEx 1 β = β1 := by
    rw [hβ_eq, map_add, gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne 1 0 (by decide)
        (monomial_mem_gvfLevelSubmodule (by simp) _), zero_add,
      gvfLevelProj_eq_self_of_mem hβ1_mem]
  have hβ_ge2 : ∀ r : ℕ, 2 ≤ r → gvfLevelProj LtildeEx r β = 0 := fun r hr ↦ by
    rw [hβ_eq, map_add, gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne r 0 (by omega)
        (monomial_mem_gvfLevelSubmodule (by simp) _), zero_add,
      gvfLevelProj_eq_zero_of_mem_gvfLevelSubmodule_ne r 1 (by omega) hβ1_mem]
  have hβ1_ne : ∀ {μ : Fin 6 →₀ ℕ}, μ ≠ e1 → μ ≠ e4 → μ ≠ e5 → coeffVec β1 μ = 0 :=
    fun h1' h4' h5' ↦ by simp [β1, h1', h4', h5']
  have hne14 : e1 ≠ e4 := fun h ↦ by
    have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 1) h; simp [e1, e4] at this
  have hne15 : e1 ≠ e5 := fun h ↦ by
    have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 1) h; simp [e1, e5] at this
  have hne45 : e4 ≠ e5 := fun h ↦ by
    have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 4) h; simp [e4, e5] at this
  have hh1 : gvfHomolStepGen LtildeEx lamEx 1 β = h1 := by
    refine ext_coeffVec fun μ ↦ ?_
    rw [coeffVec_gvfHomolStepGen, hβ_eq, coeffVec_add, coeffVec_monomial]
    by_cases hμ1 : μ = e1
    · subst hμ1
      have hnr : ¬ IsParamResonant LtildeEx lamEx e1 := by
        rw [isParamResonant_def, hL]; simp [e1, lamEx]
      have h0e : e1 ≠ 0 := fun h ↦ by
        have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 1) h; simp [e1] at this
      rw [ite_eq_left ⟨by simp [e1], hnr⟩, ite_eq_right h0e, zero_add, hL e1]
      simp only [h1, β1, coeffVec_add, coeffVec_monomial, ite_eq_right hne14, ite_eq_right hne15]
      ext j; fin_cases j <;> simp [e1, lamEx]
    · by_cases hμ4 : μ = e4
      · subst hμ4
        have hnr : ¬ IsParamResonant LtildeEx lamEx e4 := by
          rw [isParamResonant_def, hL]; simp [e4, lamEx]
        have h0e : e4 ≠ 0 := fun h ↦ by
          have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 4) h; simp [e4] at this
        rw [ite_eq_left ⟨by simp [e4], hnr⟩, ite_eq_right h0e, zero_add, hL e4]
        simp only [h1, β1, coeffVec_add, coeffVec_monomial, ite_eq_right hne14.symm,
          ite_eq_right hne45]
        ext j; fin_cases j <;> simp [e4, lamEx]
      · by_cases hμ5 : μ = e5
        · subst hμ5
          have hnr : ¬ IsParamResonant LtildeEx lamEx e5 := by
            rw [isParamResonant_def, hL]; simp [e5, lamEx]
          have h0e : e5 ≠ 0 := fun h ↦ by
            have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 5) h; simp [e5] at this
          rw [ite_eq_left ⟨by simp [e5], hnr⟩, ite_eq_right h0e, zero_add, hL e5]
          simp only [h1, β1, coeffVec_add, coeffVec_monomial, ite_eq_right hne15.symm,
            ite_eq_right hne45.symm]
          ext j; fin_cases j <;> simp [e5, lamEx]
        · have hz : coeffVec h1 μ = 0 := by simp [h1, hμ1, hμ4, hμ5]
          rw [hz, hβ1_ne hμ1 hμ4 hμ5, add_zero]
          split_ifs with hc hμ0
          · subst hμ0; simp at hc
          · exact smul_zero _
          · rfl
  have hr1 : gvfHomolStepRes LtildeEx lamEx 1 β = 0 := by
    refine ext_coeffVec fun μ ↦ ?_
    rw [coeffVec_gvfHomolStepRes, coeffVec_zero]
    split_ifs with hc
    · obtain ⟨hdeg, hres⟩ := hc
      have hμ0 : μ ≠ 0 := fun h ↦ by subst h; simp at hdeg
      rw [hβ_eq, coeffVec_add, coeffVec_monomial, ite_eq_right hμ0, zero_add]
      by_cases hμ1 : μ = e1
      · subst hμ1; exfalso; rw [isParamResonant_def, hL] at hres; simp [e1, lamEx] at hres
      · by_cases hμ4 : μ = e4
        · subst hμ4; exfalso; rw [isParamResonant_def, hL] at hres; simp [e4, lamEx] at hres
        · by_cases hμ5 : μ = e5
          · subst hμ5; exfalso; rw [isParamResonant_def, hL] at hres; simp [e5, lamEx] at hres
          · exact hβ1_ne hμ1 hμ4 hμ5
    · rfl
  set seq1 := gvfExactSeq LtildeEx lamEx 1 β
  set seq2 := gvfExactSeq LtildeEx lamEx 2 β
  set seq3 := gvfExactSeq LtildeEx lamEx 3 β
  set seq4 := gvfExactSeq LtildeEx lamEx 4 β
  have hb1 : gvfHomolStepGen LtildeEx lamEx 1 β ∈ gvfLevelGeSubmodule (F := ℚ) LtildeEx 1 :=
    gvfLevelSubmodule_le_gvfLevelGeSubmodule LtildeEx 1
      (gvfHomolStepGen_mem_gvfLevelSubmodule LtildeEx lamEx 1 β)
  have hseq1_nf := gvf_th_nf LtildeEx lamEx (by decide : 1 ≤ 1) β hβ0
    (isGVFLevelNormalFormUpTo_zero LtildeEx lamEx β)
  have hseq1_0 : gvfLevelProj LtildeEx 0 seq1 = monomial 0 lamEx :=
    (hseq1_nf.1 0 (by decide)).trans hβ0
  have hseq1_1 : gvfLevelProj LtildeEx 1 seq1 = 0 := hseq1_nf.2.1.trans hr1
  have hlie_h1_0 : ⁅h1, monomial (Ltilde := LtildeEx) 0 lamEx⁆ = -β1 := by
    have h := lie_monomial_zero_gvfHomolStepGen LtildeEx lamEx 1 β
    rw [← lie_skew, hh1, hβ1, hr1, sub_zero] at h
    exact neg_eq_iff_eq_neg.mp h
  have hseq1_2_eq : gvfLevelProj LtildeEx 2 seq1 = (2⁻¹ : ℚ) • ⁅h1, β1⁆ := by
    change gvfLevelProj LtildeEx 2 (gvfExpAd (gvfHomolStepGen LtildeEx lamEx 1 β) β hb1) = _
    rw [gvfLevelProj_gvfExpAd LtildeEx _ β hb1
      (gvfHomolStepGen_mem_gvfLevelSubmodule LtildeEx lamEx 1 β) 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hs0 : (∑ i ∈ Finset.range 3, if i * 1 + 0 = 2 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (GeneralizedVectorField LtildeEx ℚ)
            (gvfHomolStepGen LtildeEx lamEx 1 β))^[i]) (gvfLevelProj LtildeEx 0 β)) else 0) =
        (-2⁻¹ : ℚ) • ⁅h1, β1⁆ := by
      rw [Finset.sum_eq_single 2 (fun i _ hi ↦ ite_eq_right (by omega)) (by simp), ite_eq_left rfl,
        hβ0, hh1]
      have hfac : ((Nat.factorial 2 : ℚ)⁻¹ : ℚ) = 2⁻¹ := by norm_num
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hfac, Function.iterate_succ_apply',
        Function.iterate_zero_apply, LieAlgebra.ad_apply, hlie_h1_0, lie_neg, smul_neg, neg_smul]
    have hs1 : (∑ i ∈ Finset.range 3, if i * 1 + 1 = 2 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (GeneralizedVectorField LtildeEx ℚ)
            (gvfHomolStepGen LtildeEx lamEx 1 β))^[i]) (gvfLevelProj LtildeEx 1 β)) else 0) =
        ⁅h1, β1⁆ := by
      rw [Finset.sum_eq_single 1 (fun i _ hi ↦ ite_eq_right (by omega)) (by simp), ite_eq_left rfl,
        hβ1, hh1]
      simp [LieAlgebra.ad_apply]
    have hs2 : (∑ i ∈ Finset.range 3, if i * 1 + 2 = 2 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (GeneralizedVectorField LtildeEx ℚ)
            (gvfHomolStepGen LtildeEx lamEx 1 β))^[i]) (gvfLevelProj LtildeEx 2 β)) else 0) =
        0 := by
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ ite_eq_right (by omega)) (by simp), ite_eq_left rfl,
        hβ_ge2 2 le_rfl]
      simp
    rw [hs0, hs1, hs2, add_zero]; module
  set ad1 : GeneralizedVectorField LtildeEx ℚ :=
    monomial (e1 + e4) ![2, -2] + monomial (e4 + e5) ![0, 2]
  have hbcv : ∀ (μ ν : Fin 6 →₀ ℕ) (θ φ : Fin 2 → ℚ),
      bracketCoeffVec LtildeEx μ ν θ φ =
        ((paramExpMap LtildeEx ν 0 : ℚ) * θ 0 + (paramExpMap LtildeEx ν 1 : ℚ) * θ 1) • φ -
          ((paramExpMap LtildeEx μ 0 : ℚ) * φ 0 + (paramExpMap LtildeEx μ 1 : ℚ) * φ 1) • θ := by
    intro μ ν θ φ
    rw [bracketCoeffVec_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have had1 : gvfTruncLe κ ⁅h1, β1⁆ = ad1 := by
    simp only [h1, β1, add_lie, lie_add, lie_monomial, gvfTruncLe_add]
    have h2e1 : ¬ (e1 + e1 ≤ κ) := fun h ↦ by
      have := Finsupp.le_def.mp h 1; simp [e1, κ] at this
    have h2e5 : ¬ (e5 + e5 ≤ κ) := fun h ↦ by
      have := Finsupp.le_def.mp h 5; simp [e5, κ] at this
    have h14 : e1 + e4 ≤ κ := Finsupp.le_def.mpr fun q ↦ by fin_cases q <;> simp [e1, e4, κ]
    have h15 : e1 + e5 ≤ κ := Finsupp.le_def.mpr fun q ↦ by fin_cases q <;> simp [e1, e5, κ]
    have h44 : e4 + e4 ≤ κ := Finsupp.le_def.mpr fun q ↦ by fin_cases q <;> simp [e4, κ]
    have h45 : e4 + e5 ≤ κ := Finsupp.le_def.mpr fun q ↦ by fin_cases q <;> simp [e4, e5, κ]
    have h41 : e4 + e1 ≤ κ := add_comm e4 e1 ▸ h14
    have h51 : e5 + e1 ≤ κ := add_comm e5 e1 ▸ h15
    have h54 : e5 + e4 ≤ κ := add_comm e5 e4 ▸ h45
    simp only [gvfTruncLe_monomial, ite_eq_right h2e1, ite_eq_right h2e5, ite_eq_left h14,
      ite_eq_left h15, ite_eq_left h44, ite_eq_left h45, ite_eq_left h41, ite_eq_left h51,
      ite_eq_left h54, add_zero, zero_add]
    have v14 : bracketCoeffVec (F := ℚ) LtildeEx e1 e4 ![-1, 0] ![0, 1] = ![1, -1] := by
      rw [hbcv, hL e1, hL e4]; ext j; fin_cases j <;> simp [e1, e4]
    have v15 : bracketCoeffVec (F := ℚ) LtildeEx e1 e5 ![-1, 0] ![0, 1] = ![1, 0] := by
      rw [hbcv, hL e1, hL e5]; ext j; fin_cases j <;> simp [e1, e5]
    have v41 : bracketCoeffVec (F := ℚ) LtildeEx e4 e1 ![0, 1] ![1, 0] = ![1, -1] := by
      rw [hbcv, hL e4, hL e1]; ext j; fin_cases j <;> simp [e1, e4]
    have v44 : bracketCoeffVec (F := ℚ) LtildeEx e4 e4 ![0, 1] ![0, 1] = 0 := by
      rw [hbcv, hL e4]; ext j; fin_cases j <;> simp [e4]
    have v45 : bracketCoeffVec (F := ℚ) LtildeEx e4 e5 ![0, 1] ![0, 1] = ![0, 1] := by
      rw [hbcv, hL e4, hL e5]; ext j; fin_cases j <;> simp [e4, e5]
    have v51 : bracketCoeffVec (F := ℚ) LtildeEx e5 e1 ![0, -1] ![1, 0] = ![-1, 0] := by
      rw [hbcv, hL e5, hL e1]; ext j; fin_cases j <;> simp [e1, e5]
    have v54 : bracketCoeffVec (F := ℚ) LtildeEx e5 e4 ![0, -1] ![0, 1] = ![0, 1] := by
      rw [hbcv, hL e5, hL e4]; ext j; fin_cases j <;> simp [e4, e5]
    rw [v14, v15, v41, v44, v45, v51, v54, monomial_zero_right, add_zero,
      add_comm e4 e1, add_comm e5 e1, add_comm e5 e4]
    have hm15 : monomial (Ltilde := LtildeEx) (e1 + e5) (![-1, 0] : Fin 2 → ℚ) =
        -monomial (e1 + e5) ![1, 0] := by
      rw [← monomial_neg_right]; congr 1; ext j; fin_cases j <;> simp
    have hm14 : monomial (Ltilde := LtildeEx) (e1 + e4) (![2, -2] : Fin 2 → ℚ) =
        monomial (e1 + e4) ![1, -1] + monomial (e1 + e4) ![1, -1] := by
      rw [← monomial_add_right]; congr 1; ext j; fin_cases j <;> norm_num
    have hm45 : monomial (Ltilde := LtildeEx) (e4 + e5) (![0, 2] : Fin 2 → ℚ) =
        monomial (e4 + e5) ![0, 1] + monomial (e4 + e5) ![0, 1] := by
      rw [← monomial_add_right]; congr 1; ext j; fin_cases j <;> norm_num
    change _ = monomial (e1 + e4) ![2, -2] + monomial (e4 + e5) ![0, 2]
    rw [hm15, hm14, hm45]
    abel
  have hh2_trunc : gvfTruncLe κ (gvfHomolStepGen LtildeEx lamEx 2 seq1) = 0 := by
    rw [← gvfTruncLe_gvfHomolStepGen, ← gvfTruncLe_zero (Ltilde := LtildeEx) (F := ℚ) κ]
    refine (gvfTruncLe_eq_iff κ _ _).mpr fun μ _ ↦ ?_
    rw [coeffVec_gvfHomolStepGen, coeffVec_zero]
    split_ifs with hc
    · have hproj : coeffVec (gvfTruncLe κ seq1) μ =
          coeffVec (gvfTruncLe κ (gvfLevelProj LtildeEx 2 seq1)) μ := by
        rw [gvfTruncLe_gvfLevelProj, coeffVec_gvfLevelProj, ite_eq_left hc.1]
      rw [hproj, hseq1_2_eq, gvfTruncLe_smul, had1, coeffVec_smul]
      have hne_14 : μ ≠ e1 + e4 := by
        rintro rfl; apply hc.2; rw [isParamResonant_def, hL]; simp [e1, e4, lamEx]
      have hne_45 : μ ≠ e4 + e5 := by
        rintro rfl; apply hc.2; rw [isParamResonant_def, hL]; simp [e4, e5, lamEx]
      simp [ad1, hne_14, hne_45]
    · rfl
  have hseq2_nf := isGVFLevelNormalFormUpTo_gvfExactSeq LtildeEx lamEx 1 β hβ0
  have hseq2_step := gvf_th_nf LtildeEx lamEx (by decide : 1 ≤ 2) seq1 hseq1_0 hseq2_nf.1
  have hseq2_1 : gvfLevelProj LtildeEx 1 seq2 = 0 :=
    (hseq2_step.1 1 (by decide)).trans hseq1_1
  have hseq2_4 : gvfTruncLe κ (gvfLevelProj LtildeEx 4 seq2) =
      gvfTruncLe κ (gvfLevelProj LtildeEx 4 seq1) := by
    have hb2 : gvfHomolStepGen LtildeEx lamEx 2 seq1 ∈ gvfLevelGeSubmodule (F := ℚ) LtildeEx 1 :=
      gvfLevelGeSubmodule_antitone LtildeEx (by decide)
        (gvfLevelSubmodule_le_gvfLevelGeSubmodule LtildeEx 2
          (gvfHomolStepGen_mem_gvfLevelSubmodule LtildeEx lamEx 2 seq1))
    change gvfTruncLe κ (gvfLevelProj LtildeEx 4
      (gvfExpAd (gvfHomolStepGen LtildeEx lamEx 2 seq1) seq1 hb2)) = _
    rw [gvfLevelProj_gvfExpAd LtildeEx _ seq1 hb2
      (gvfHomolStepGen_mem_gvfLevelSubmodule LtildeEx lamEx 2 seq1) 4, gvfTruncLe_sum]
    rw [Finset.sum_eq_single 4]
    · rw [gvfTruncLe_sum, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        split_ifs with heq
        · exfalso; omega
        · exact gvfTruncLe_zero κ
      · intro hn; exact absurd (Finset.mem_range.mpr (by decide)) hn
    · intro k hk hk4
      rw [gvfTruncLe_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with heq
      · cases i with
        | zero => exfalso; simp only [zero_mul, zero_add] at heq; exact hk4 heq
        | succ j =>
          rw [gvfTruncLe_smul, Function.iterate_succ_apply', LieAlgebra.ad_apply,
            ← gvfTruncLe_lie_eq, hh2_trunc]
          simp
      · exact gvfTruncLe_zero κ
    · intro hn; exact absurd (Finset.mem_range.mpr (by decide)) hn
  have hseq3_4 : gvfLevelProj LtildeEx 4 seq3 = gvfLevelProj LtildeEx 4 seq2 := by
    have hb3 : gvfHomolStepGen LtildeEx lamEx 3 seq2 ∈ gvfLevelGeSubmodule (F := ℚ) LtildeEx 1 :=
      gvfLevelGeSubmodule_antitone LtildeEx (by decide)
        (gvfLevelSubmodule_le_gvfLevelGeSubmodule LtildeEx 3
          (gvfHomolStepGen_mem_gvfLevelSubmodule LtildeEx lamEx 3 seq2))
    change gvfLevelProj LtildeEx 4
      (gvfExpAd (gvfHomolStepGen LtildeEx lamEx 3 seq2) seq2 hb3) = _
    rw [gvfLevelProj_gvfExpAd LtildeEx _ seq2 hb3
      (gvfHomolStepGen_mem_gvfLevelSubmodule LtildeEx lamEx 3 seq2) 4, Finset.sum_eq_single 4]
    · rw [Finset.sum_eq_single 0 (fun i _ hi0 ↦ ite_eq_right (by omega)) (by simp)]
      simp
    · intro k hk hk4
      rw [Finset.mem_range] at hk
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with heq
      · have hik : (i = 0 ∧ k = 4) ∨ (i = 1 ∧ k = 1) := by
          rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
          · obtain rfl : i = 0 := by omega
            left; omega
          · right; omega
          · have := Nat.mul_le_mul_right 3 hi2; omega
        rcases hik with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hk4
        · simp [hseq2_1, LieAlgebra.ad_apply]
      · rfl
    · intro hn; exact absurd (Finset.mem_range.mpr (by decide)) hn
  have hseq3_nf := isGVFLevelNormalFormUpTo_gvfExactSeq LtildeEx lamEx 3 β hβ0
  have hseq4_step := gvf_th_nf LtildeEx lamEx (by decide : 1 ≤ 4) seq3 (hseq3_nf.2.trans hβ0)
    (by simpa using hseq3_nf.1)
  have hκ_deg : κ.degree = 4 := by simp [κ]
  have hres4_eq : coeffVec res4 κ = coeffVec (gvfLevelProj LtildeEx 4 seq1) κ := by
    have hc1 := coeffVec_algBRun_kappa_gvfTruncLe LtildeEx lamEx 4 κ αEx
    have hc2 := congrArg (fun w : GeneralizedVectorField LtildeEx ℚ ↦ coeffVec w κ)
      (algBRun_eq_gvfExactSeq_gvfLevelProj LtildeEx lamEx 4 β le_rfl)
    rw [coeffVec_gvfLevelProj, ite_eq_left hκ_deg] at hc2
    have hc3 := congrArg (fun w : GeneralizedVectorField LtildeEx ℚ ↦ coeffVec w κ)
      hseq4_step.2.1
    rw [coeffVec_gvfHomolStepRes, ite_eq_left ⟨hκ_deg, hκres⟩] at hc3
    have hc4 := congrArg (fun w : GeneralizedVectorField LtildeEx ℚ ↦ coeffVec w κ) hseq3_4
    rw [coeffVec_gvfLevelProj, ite_eq_left hκ_deg] at hc4
    have hc5 := congrArg (fun w : GeneralizedVectorField LtildeEx ℚ ↦ coeffVec w κ) hseq2_4
    rw [coeffVec_gvfTruncLe, coeffVec_gvfTruncLe, ite_eq_left le_rfl, ite_eq_left le_rfl] at hc5
    exact hc1.symm.trans (hc2.trans (hc3.trans (hc4.trans hc5)))
  have hseq1_4 : gvfLevelProj LtildeEx 4 seq1 =
      (8⁻¹ : ℚ) • ⁅h1, ⁅h1, ⁅h1, β1⁆⁆⁆ := by
    change gvfLevelProj LtildeEx 4 (gvfExpAd (gvfHomolStepGen LtildeEx lamEx 1 β) β hb1) = _
    rw [gvfLevelProj_gvfExpAd LtildeEx _ β hb1
      (gvfHomolStepGen_mem_gvfLevelSubmodule LtildeEx lamEx 1 β) 4]
    have hsum0 : (∑ i ∈ Finset.range 5, if i * 1 + 0 = 4 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (GeneralizedVectorField LtildeEx ℚ)
            (gvfHomolStepGen LtildeEx lamEx 1 β))^[i]) (gvfLevelProj LtildeEx 0 β)) else 0) =
        (-24⁻¹ : ℚ) • ⁅h1, ⁅h1, ⁅h1, β1⁆⁆⁆ := by
      rw [Finset.sum_eq_single 4 (fun i _ hi ↦ ite_eq_right (by omega)) (by simp), ite_eq_left rfl,
        hβ0, hh1]
      have hfac : ((Nat.factorial 4 : ℚ)⁻¹ : ℚ) = 24⁻¹ := by norm_num [Nat.factorial]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hfac, Function.iterate_succ_apply',
        Function.iterate_zero_apply, LieAlgebra.ad_apply, hlie_h1_0, lie_neg, smul_neg, neg_smul]
    have hsum1 : (∑ i ∈ Finset.range 5, if i * 1 + 1 = 4 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (GeneralizedVectorField LtildeEx ℚ)
            (gvfHomolStepGen LtildeEx lamEx 1 β))^[i]) (gvfLevelProj LtildeEx 1 β)) else 0) =
        (6⁻¹ : ℚ) • ⁅h1, ⁅h1, ⁅h1, β1⁆⁆⁆ := by
      rw [Finset.sum_eq_single 3 (fun i _ hi ↦ ite_eq_right (by omega)) (by simp), ite_eq_left rfl,
        hβ1, hh1]
      have hfac : ((Nat.factorial 3 : ℚ)⁻¹ : ℚ) = 6⁻¹ := by norm_num [Nat.factorial]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hfac, Function.iterate_succ_apply',
        Function.iterate_zero_apply, LieAlgebra.ad_apply]
    have had0 : ∀ k : ℕ,
        (((LieAlgebra.ad ℚ (GeneralizedVectorField LtildeEx ℚ)
          (gvfHomolStepGen LtildeEx lamEx 1 β))^[k]) 0) = 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    have hsum_hi : ∀ r : ℕ, 2 ≤ r → (∑ i ∈ Finset.range 5, if i * 1 + r = 4 then
        (algebraMap ℚ ℚ (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad ℚ (GeneralizedVectorField LtildeEx ℚ)
            (gvfHomolStepGen LtildeEx lamEx 1 β))^[i]) (gvfLevelProj LtildeEx r β)) else 0) = 0 :=
      fun r hr ↦ Finset.sum_eq_zero fun i _ ↦ by
        split_ifs
        · rw [hβ_ge2 r hr, had0, smul_zero]
        · rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hsum0, hsum1,
      hsum_hi 2 (by decide), hsum_hi 3 (by decide), hsum_hi 4 (by decide),
      add_zero, add_zero, add_zero]
    module
  set ad2 : GeneralizedVectorField LtildeEx ℚ :=
    monomial (e1 + 2 • e4) ![2, -4] + monomial (e1 + e4 + e5) ![0, -2] +
      monomial (2 • e4 + e5) ![0, 2]
  have had2 : gvfTruncLe κ ⁅h1, ad1⁆ = ad2 := by
    simp only [h1, ad1, add_lie, lie_add, lie_monomial, gvfTruncLe_add]
    have hn114 : ¬ (e1 + (e1 + e4) ≤ κ) := fun h ↦ by
      have := Finsupp.le_def.mp h 1; simp [e1, e4, κ] at this
    have hn545 : ¬ (e5 + (e4 + e5) ≤ κ) := fun h ↦ by
      have := Finsupp.le_def.mp h 5; simp [e4, e5, κ] at this
    have h145 : e1 + e4 + e5 ≤ κ := Finsupp.le_def.mpr fun q ↦ by
      fin_cases q <;> simp [e1, e4, e5, κ]
    have h414 : e1 + 2 • e4 ≤ κ := Finsupp.le_def.mpr fun q ↦ by
      fin_cases q <;> simp [e1, e4, κ]
    have h445 : 2 • e4 + e5 ≤ κ := Finsupp.le_def.mpr fun q ↦ by
      fin_cases q <;> simp [e4, e5, κ]
    have eq145 : e1 + (e4 + e5) = e1 + e4 + e5 := by
      ext q; fin_cases q <;> simp [e1, e4, e5]
    have eq414 : e4 + (e1 + e4) = e1 + 2 • e4 := by
      ext q; fin_cases q <;> simp [e1, e4]
    have eq445 : e4 + (e4 + e5) = 2 • e4 + e5 := by
      ext q; fin_cases q <;> simp [e4, e5]
    have eq514 : e5 + (e1 + e4) = e1 + e4 + e5 := by
      ext q; fin_cases q <;> simp [e1, e4, e5]
    have w145 : bracketCoeffVec (F := ℚ) LtildeEx e1 (e4 + e5) ![-1, 0] ![0, 2] = ![2, -2] := by
      rw [hbcv, hL e1, hL (e4 + e5)]; ext j; fin_cases j <;> simp [e1, e4, e5]
    have w414 : bracketCoeffVec (F := ℚ) LtildeEx e4 (e1 + e4) ![0, 1] ![2, -2] = ![2, -4] := by
      rw [hbcv, hL e4, hL (e1 + e4)]; ext j; fin_cases j <;> simp [e1, e4]; norm_num
    have w445 : bracketCoeffVec (F := ℚ) LtildeEx e4 (e4 + e5) ![0, 1] ![0, 2] = ![0, 2] := by
      rw [hbcv, hL e4, hL (e4 + e5)]; ext j; fin_cases j <;> simp [e4, e5]
    have w514 : bracketCoeffVec (F := ℚ) LtildeEx e5 (e1 + e4) ![0, -1] ![2, -2] = ![-2, 0] := by
      rw [hbcv, hL e5, hL (e1 + e4)]; ext j; fin_cases j <;> simp [e1, e4, e5]
    rw [w145, w414, w445, w514]
    simp only [gvfTruncLe_monomial, ite_eq_right hn114, ite_eq_right hn545, eq145, eq414, eq445,
      eq514, ite_eq_left h145, ite_eq_left h414, ite_eq_left h445, zero_add, add_zero]
    have hm145 : monomial (Ltilde := LtildeEx) (e1 + e4 + e5) (![2, -2] : Fin 2 → ℚ) =
        monomial (e1 + e4 + e5) ![0, -2] - monomial (e1 + e4 + e5) ![-2, 0] := by
      rw [eq_sub_iff_add_eq, ← monomial_add_right]; congr 1; ext j; fin_cases j <;> norm_num
    change _ = monomial (e1 + 2 • e4) ![2, -4] + monomial (e1 + e4 + e5) ![0, -2] +
      monomial (2 • e4 + e5) ![0, 2]
    rw [hm145]
    abel
  have had3 : coeffVec ⁅h1, ad2⁆ κ = ![0, -8] := by
    simp only [h1, ad2, add_lie, lie_add, lie_monomial, coeffVec_add, coeffVec_monomial]
    have h1_144 : e1 + (e1 + 2 • e4) ≠ κ := fun h ↦ by
      have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 1) h; simp [e1, e4, κ] at this
    have h1_145 : e1 + (e1 + e4 + e5) ≠ κ := fun h ↦ by
      have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 1) h; simp [e1, e4, e5, κ] at this
    have h4_144 : e4 + (e1 + 2 • e4) ≠ κ := fun h ↦ by
      have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 4) h; simp [e1, e4, κ] at this
    have h4_445 : e4 + (2 • e4 + e5) ≠ κ := fun h ↦ by
      have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 4) h; simp [e4, e5, κ] at this
    have h5_145 : e5 + (e1 + e4 + e5) ≠ κ := fun h ↦ by
      have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 5) h; simp [e1, e4, e5, κ] at this
    have h5_445 : e5 + (2 • e4 + e5) ≠ κ := fun h ↦ by
      have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d 5) h; simp [e4, e5, κ] at this
    have eq1_445 : κ = e1 + (2 • e4 + e5) := by
      ext q; fin_cases q <;> simp [κ, e1, e4, e5]
    have eq4_145 : κ = e4 + (e1 + e4 + e5) := by
      ext q; fin_cases q <;> simp [κ, e1, e4, e5]
    have eq5_144 : κ = e5 + (e1 + 2 • e4) := by
      ext q; fin_cases q <;> simp [κ, e1, e4, e5]
    rw [ite_eq_right h1_144.symm, ite_eq_right h1_145.symm, ite_eq_left eq1_445,
      ite_eq_right h4_144.symm, ite_eq_left eq4_145, ite_eq_right h4_445.symm,
      ite_eq_left eq5_144, ite_eq_right h5_145.symm, ite_eq_right h5_445.symm]
    have u1 : bracketCoeffVec (F := ℚ) LtildeEx e1 (2 • e4 + e5) ![-1, 0] ![0, 2] = ![2, -4] := by
      rw [hbcv, hL e1, hL (2 • e4 + e5)]; ext j; fin_cases j <;> simp [e1, e4, e5]; norm_num
    have u2 : bracketCoeffVec (F := ℚ) LtildeEx e4 (e1 + e4 + e5) ![0, 1] ![0, -2] = ![0, -4] := by
      rw [hbcv, hL e4, hL (e1 + e4 + e5)]; ext j; fin_cases j <;> simp [e1, e4, e5]; norm_num
    have u3 : bracketCoeffVec (F := ℚ) LtildeEx e5 (e1 + 2 • e4) ![0, -1] ![2, -4] = ![-2, 0] := by
      rw [hbcv, hL e5, hL (e1 + 2 • e4)]; ext j; fin_cases j <;> simp [e1, e4, e5]
    rw [u1, u2, u3]
    ext j; fin_cases j <;> simp; norm_num
  have htrunc_chain : gvfTruncLe κ ⁅h1, ⁅h1, ⁅h1, β1⁆⁆⁆ = gvfTruncLe κ ⁅h1, ad2⁆ := by
    calc gvfTruncLe κ ⁅h1, ⁅h1, ⁅h1, β1⁆⁆⁆
        = gvfTruncLe κ ⁅h1, gvfTruncLe κ ⁅h1, ⁅h1, β1⁆⁆⁆ :=
          gvfTruncLe_lie_congr rfl (gvfTruncLe_idem κ _).symm
      _ = gvfTruncLe κ ⁅h1, gvfTruncLe κ ⁅h1, gvfTruncLe κ ⁅h1, β1⁆⁆⁆ := by
          congr 2; exact gvfTruncLe_lie_congr rfl (gvfTruncLe_idem κ _).symm
      _ = gvfTruncLe κ ⁅h1, ad2⁆ := by rw [had1, had2]
  have hκ_ad : coeffVec ⁅h1, ⁅h1, ⁅h1, β1⁆⁆⁆ κ = ![0, -8] := by
    have hc := congrArg (fun w : GeneralizedVectorField LtildeEx ℚ ↦ coeffVec w κ) htrunc_chain
    rwa [coeffVec_gvfTruncLe, coeffVec_gvfTruncLe, ite_eq_left le_rfl, ite_eq_left le_rfl,
      had3] at hc
  refine ⟨hμ3, hκres, ?_⟩
  rw [hres4_eq, hseq1_4, coeffVec_smul, hκ_ad]
  ext j; fin_cases j <;> simp

end ConcreteWitnesses

end LevelRankAndBasis

end Papers.arxiv_2305_01739
