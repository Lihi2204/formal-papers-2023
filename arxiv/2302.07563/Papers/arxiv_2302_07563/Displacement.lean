module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Laskin, "Stretched Coherent States",
   arXiv:2302.07563 (v1), https://arxiv.org/abs/2302.07563v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07563.Defs
public import PaperLib.Analysis.BanachAlgebra.CommutatorExponential

/-!
# Stretched Displacement Operator (`arXiv:2302.07563v1`, Section 4)

Formalizes the stretched displacement operator `D_σ(ζ)` and all properties proved in Section 4 of
Nick Laskin, *Stretched Coherent States* (`arXiv:2302.07563v1`), under standard Lean axioms.

## Main declarations

* Unitarity (`eq7.24a`) and Stone generator (`eq7.24`, `eq7.24_1`):
  `stretchedDisplacement_unitary_left`, `stretchedDisplacement_unitary_right`,
  `stretchedDisplacement_adjoint`, `hasDerivAt_stretchedDisplacement_line`.
* Baker–Campbell–Hausdorff formula (`eq7.24b`, `eq.7.24c`):
  `baker_campbell_hausdorff`.
* Commutation, conjugation, multiplication law, and overcompleteness
  (`eq7.26`–`eq7.31`, `eq7.23`):
  `annihil_stretchedDisplacement_sub`, `stretchedDisplacement_symm_annihil_stretchedDisplacement`,
  `stretchedDisplacement_annihil_stretchedDisplacement_symm`, `stretchedDisplacement_comp`,
  `inner_stretchedCoherentState_stretchedCoherentState`.
* Matrix elements and Laguerre generating function (`eq7.32`–`eq7.34`):
  `inner_numberState_stretchedDisplacement_numberState`,
  `inner_numberState_stretchedDisplacement_numberState_of_ne_zero`,
  `tsum_genLaguerre_sub_mul_pow_eq`, `inner_numberState_stretchedDisplacement_self`.
* Normal and anti-normal ordered disentangling (`eq7.25a`, `eq7.25b`):
  `smoothSubmodule`, `annihilIter`, `createIter`,
  `stretchedDisplacement_expVec_eq_normalOrdered_tsum`,
  `stretchedDisplacement_numberState_eq_normalOrdered_tsum`,
  `stretchedDisplacement_expVec_eq_antiNormalOrdered_tsum`,
  `stretchedDisplacement_numberState_eq_antiNormalOrdered_tsum`.

## Source correspondence

* Section 4 (`\section{Stretched displacement operator}`) of
  `N_Laskin_Stretched_Coherent_States_20230215.tex` (`arXiv:2302.07563v1`):
  `eq7.24`, `eq7.24_1`, `eq7.24a`, `eq7.24b`, `eq.7.24c`, `eq7.25a`, `eq7.25b`,
  `eq7.26`, `eq7.27`, `eq7.28`, `eq7.31`, `eq7.32`, `eq7.33`, `eq7.34`, `eq7.23`.

## Formalization Notes

None for Section 4.
-/

public section

noncomputable section

open Complex Filter PaperLib PaperLib.SymmetricFock SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Nat

namespace Papers.arxiv_2302_07563

/-! ### 1. Complex Power Norms, Unitarity, and Stone Generator (`eq7.24`–`eq7.24a`) -/

private lemma norm_cpow_ofReal (σ : ℝ) (ζ : ℂ) : ‖ζ ^ (σ : ℂ)‖ = ‖ζ‖ ^ σ := by
  by_cases hζ : ζ = 0
  · subst hζ
    by_cases hσ : σ = 0
    · subst hσ; simp
    · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hσ), norm_zero, Real.zero_rpow hσ]
  · rw [Complex.cpow_def_of_ne_zero hζ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
      Real.rpow_def_of_pos (norm_pos_iff.mpr hζ)]

private lemma norm_sq_cpow_ofReal (σ : ℝ) (ζ : ℂ) : ‖ζ ^ (σ : ℂ)‖ ^ 2 = ‖ζ‖ ^ (2 * σ) := by
  rw [norm_cpow_ofReal, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ζ), mul_comm σ 2]

private lemma cpow_ofReal_ne_zero (σ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) : ζ ^ (σ : ℂ) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hζ]; exact Complex.exp_ne_zero _

theorem mem_annihil_domain_iff {Ψ : SymFock ℂ} :
    Ψ ∈ annihil.domain ↔ Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [annihil_def, annihilOp_domain]

theorem mem_create_domain_iff {Ψ : SymFock ℂ} :
    Ψ ∈ create.domain ↔ Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [create_def, createOp_domain]

theorem annihil_apply_eq {Ψ : SymFock ℂ} (h1 : Ψ ∈ annihil.domain)
    (h2 : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    annihil ⟨Ψ, h1⟩ = annihilOp (1 : ℂ) ⟨Ψ, h2⟩ := by
  revert h1; rw [annihil_def]; exact fun _ ↦ rfl

theorem create_apply_eq {Ψ : SymFock ℂ} (h1 : Ψ ∈ create.domain)
    (h2 : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    create ⟨Ψ, h1⟩ = createOp (1 : ℂ) ⟨Ψ, h2⟩ := by
  revert h1; rw [create_def]; exact fun _ ↦ rfl

theorem annihil_apply_dom (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    annihil ⟨(Ψ : SymFock ℂ), mem_annihil_domain_iff.mpr Ψ.2⟩ = annihilOp (1 : ℂ) Ψ :=
  annihil_apply_eq (mem_annihil_domain_iff.mpr Ψ.2) Ψ.2

theorem create_apply_dom (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    create ⟨(Ψ : SymFock ℂ), mem_create_domain_iff.mpr Ψ.2⟩ = createOp (1 : ℂ) Ψ :=
  create_apply_eq (mem_create_domain_iff.mpr Ψ.2) Ψ.2

theorem annihilOp_smul_left (α f : ℂ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    annihilOp (α • f) Ψ = conj α • annihilOp f Ψ := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [annihilOp_apply, lp.coeFn_smul, Pi.smul_apply, annihilOp_apply, annihilSector_smul_vec,
    smul_apply]

theorem createOp_smul_left (α f : ℂ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    createOp (α • f) Ψ = α • createOp f Ψ := by
  refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero => simp [createOp_apply_zero]
  | succ m =>
    rw [createOp_apply_succ, lp.coeFn_smul, Pi.smul_apply, createOp_apply_succ,
      createSector_smul_vec, smul_apply]

theorem antiFieldOp_complex_apply (α : ℂ) (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    antiFieldOp α Ψ =
      α • create ⟨Ψ, mem_create_domain_iff.mpr Ψ.2⟩ -
        conj α • annihil ⟨Ψ, mem_annihil_domain_iff.mpr Ψ.2⟩ := by
  have hcr := createOp_smul_left α (1 : ℂ) Ψ
  have han := annihilOp_smul_left α (1 : ℂ) Ψ
  rw [smul_eq_mul, mul_one] at hcr han
  rw [antiFieldOp_apply, hcr, han, create_apply_dom Ψ, annihil_apply_dom Ψ]

@[simp]
theorem stretchedDisplacement_symm (σ : ℝ) (ζ : ℂ) :
    (stretchedDisplacement σ ζ).symm = weylOp (-(ζ ^ (σ : ℂ))) := by
  rw [stretchedDisplacement_def, weylOp_symm]

theorem stretchedDisplacement_adjoint (σ : ℝ) (ζ : ℂ) :
    (stretchedDisplacement σ ζ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      (stretchedDisplacement σ ζ).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  LinearIsometryEquiv.adjoint_eq_symm (stretchedDisplacement σ ζ)

theorem stretchedDisplacement_unitary_left (σ : ℝ) (ζ : ℂ) (Ψ : SymFock ℂ) :
    (stretchedDisplacement σ ζ).symm (stretchedDisplacement σ ζ Ψ) = Ψ :=
  (stretchedDisplacement σ ζ).symm_apply_apply Ψ

theorem stretchedDisplacement_unitary_right (σ : ℝ) (ζ : ℂ) (Ψ : SymFock ℂ) :
    stretchedDisplacement σ ζ ((stretchedDisplacement σ ζ).symm Ψ) = Ψ :=
  (stretchedDisplacement σ ζ).apply_symm_apply Ψ

theorem stretchedDisplacement_adjoint_comp_self (σ : ℝ) (ζ : ℂ) :
    (stretchedDisplacement σ ζ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint.comp
        (stretchedDisplacement σ ζ).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (SymFock ℂ) := by
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, stretchedDisplacement_adjoint]
  exact stretchedDisplacement_unitary_left σ ζ Ψ

theorem stretchedDisplacement_self_comp_adjoint (σ : ℝ) (ζ : ℂ) :
    (stretchedDisplacement σ ζ).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (stretchedDisplacement σ ζ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℂ (SymFock ℂ) := by
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, stretchedDisplacement_adjoint]
  exact stretchedDisplacement_unitary_right σ ζ Ψ

theorem norm_stretchedDisplacement (σ : ℝ) (ζ : ℂ) (Ψ : SymFock ℂ) :
    ‖stretchedDisplacement σ ζ Ψ‖ = ‖Ψ‖ :=
  (stretchedDisplacement σ ζ).norm_map Ψ

theorem hasDerivAt_stretchedDisplacement_line (σ : ℝ) (ζ : ℂ)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ weylOp ((t : ℂ) • (ζ ^ (σ : ℂ))) (Ψ : SymFock ℂ))
      (weylOp ((t₀ : ℂ) • (ζ ^ (σ : ℂ)))
        ((ζ ^ (σ : ℂ)) • create ⟨Ψ, mem_create_domain_iff.mpr Ψ.2⟩ -
          conj (ζ ^ (σ : ℂ)) • annihil ⟨Ψ, mem_annihil_domain_iff.mpr Ψ.2⟩)) t₀ := by
  simpa only [antiFieldOp_complex_apply] using hasDerivAt_weylOp_line (ζ ^ (σ : ℂ)) Ψ t₀

theorem hasDerivAt_stretchedDisplacement_line_zero (σ : ℝ) (ζ : ℂ)
    (Ψ : (numberOpSqrt (H := ℂ)).domain) :
    HasDerivAt (fun t : ℝ ↦ weylOp ((t : ℂ) • (ζ ^ (σ : ℂ))) (Ψ : SymFock ℂ))
      ((ζ ^ (σ : ℂ)) • create ⟨Ψ, mem_create_domain_iff.mpr Ψ.2⟩ -
        conj (ζ ^ (σ : ℂ)) • annihil ⟨Ψ, mem_annihil_domain_iff.mpr Ψ.2⟩) 0 := by
  simpa using hasDerivAt_stretchedDisplacement_line σ ζ Ψ 0

/-! ### 2. Baker–Campbell–Hausdorff Formula (`eq7.24b`, `eq.7.24c`) -/

theorem baker_campbell_hausdorff {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {A₁ A₂ : A} (h₁ : A₁ * (A₁ * A₂ - A₂ * A₁) - (A₁ * A₂ - A₂ * A₁) * A₁ = 0)
    (h₂ : A₂ * (A₁ * A₂ - A₂ * A₁) - (A₁ * A₂ - A₂ * A₁) * A₂ = 0) :
    NormedSpace.exp (A₁ + A₂) =
      NormedSpace.exp A₁ * NormedSpace.exp A₂ *
        NormedSpace.exp (-(1 / 2 : ℂ) • (A₁ * A₂ - A₂ * A₁)) := by
  simpa only [one_div] using (NormedSpace.exp_add_eq_of_commutator_commute (𝕜 := ℂ) h₁ h₂).1

/-! ### 3. Conjugation, Multiplication Law, and Overcompleteness (`eq7.23`, `eq7.27`–`eq7.31`) -/

theorem stretchedDisplacement_mem_numberOpSqrt_domain (σ : ℝ) (ζ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    stretchedDisplacement σ ζ Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [stretchedDisplacement_def]; exact weylOp_mem_numberOpSqrt_domain (ζ ^ (σ : ℂ)) hΨ

theorem stretchedDisplacement_symm_mem_numberOpSqrt_domain (σ : ℝ) (ζ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    (stretchedDisplacement σ ζ).symm Ψ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [stretchedDisplacement_symm]; exact weylOp_mem_numberOpSqrt_domain (-(ζ ^ (σ : ℂ))) hΨ

private lemma annihilOp_one_congr {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : annihilOp (1 : ℂ) ⟨X, hX⟩ = annihilOp (1 : ℂ) ⟨Y, hY⟩ := by subst h; rfl

private lemma createOp_one_congr {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : createOp (1 : ℂ) ⟨X, hX⟩ = createOp (1 : ℂ) ⟨Y, hY⟩ := by subst h; rfl

theorem stretchedDisplacement_symm_annihil_stretchedDisplacement (σ : ℝ) (ζ : ℂ)
    {Ψ : SymFock ℂ} (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    (stretchedDisplacement σ ζ).symm
        (annihil ⟨stretchedDisplacement σ ζ Ψ,
          mem_annihil_domain_iff.mpr (stretchedDisplacement_mem_numberOpSqrt_domain σ ζ hΨ)⟩) =
      annihil ⟨Ψ, mem_annihil_domain_iff.mpr hΨ⟩ + (ζ ^ (σ : ℂ)) • Ψ := by
  have h := weylOp_symm_annihilOp_weylOp (ζ ^ (σ : ℂ)) (1 : ℂ) ⟨Ψ, hΨ⟩
  rw [annihil_apply_eq _ (stretchedDisplacement_mem_numberOpSqrt_domain σ ζ hΨ),
    annihilOp_one_congr _ (weylOp_mem_numberOpSqrt_domain _ hΨ)
      (by rw [stretchedDisplacement_def]),
    annihil_apply_eq _ hΨ, stretchedDisplacement_symm, ← weylOp_symm, h]; simp

theorem stretchedDisplacement_annihil_stretchedDisplacement_symm (σ : ℝ) (ζ : ℂ)
    {Ψ : SymFock ℂ} (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    stretchedDisplacement σ ζ
        (annihil ⟨(stretchedDisplacement σ ζ).symm Ψ,
          mem_annihil_domain_iff.mpr
            (stretchedDisplacement_symm_mem_numberOpSqrt_domain σ ζ hΨ)⟩) =
      annihil ⟨Ψ, mem_annihil_domain_iff.mpr hΨ⟩ - (ζ ^ (σ : ℂ)) • Ψ := by
  have h := weylOp_symm_annihilOp_weylOp (-(ζ ^ (σ : ℂ))) (1 : ℂ) ⟨Ψ, hΨ⟩
  have hsymm : stretchedDisplacement σ ζ = (weylOp (-(ζ ^ (σ : ℂ)))).symm := by
    rw [weylOp_symm, neg_neg, stretchedDisplacement_def]
  rw [annihil_apply_eq _ (stretchedDisplacement_symm_mem_numberOpSqrt_domain σ ζ hΨ),
    annihilOp_one_congr _ (weylOp_mem_numberOpSqrt_domain _ hΨ)
      (by rw [stretchedDisplacement_symm]),
    annihil_apply_eq _ hΨ, hsymm, h]; simp [sub_eq_add_neg]

theorem annihil_stretchedDisplacement_sub (σ : ℝ) (ζ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    annihil ⟨stretchedDisplacement σ ζ Ψ,
        mem_annihil_domain_iff.mpr (stretchedDisplacement_mem_numberOpSqrt_domain σ ζ hΨ)⟩ -
      stretchedDisplacement σ ζ (annihil ⟨Ψ, mem_annihil_domain_iff.mpr hΨ⟩) =
      (ζ ^ (σ : ℂ)) • stretchedDisplacement σ ζ Ψ := by
  have h := congrArg (stretchedDisplacement σ ζ)
    (stretchedDisplacement_symm_annihil_stretchedDisplacement σ ζ hΨ)
  rw [stretchedDisplacement_unitary_right, map_add, map_smul] at h; rw [h]; abel

theorem stretchedDisplacement_symm_create_stretchedDisplacement (σ : ℝ) (ζ : ℂ)
    {Ψ : SymFock ℂ} (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    (stretchedDisplacement σ ζ).symm
        (create ⟨stretchedDisplacement σ ζ Ψ,
          mem_create_domain_iff.mpr (stretchedDisplacement_mem_numberOpSqrt_domain σ ζ hΨ)⟩) =
      create ⟨Ψ, mem_create_domain_iff.mpr hΨ⟩ + conj (ζ ^ (σ : ℂ)) • Ψ := by
  have h := weylOp_symm_createOp_weylOp (ζ ^ (σ : ℂ)) (1 : ℂ) ⟨Ψ, hΨ⟩
  rw [create_apply_eq _ (stretchedDisplacement_mem_numberOpSqrt_domain σ ζ hΨ),
    createOp_one_congr _ (weylOp_mem_numberOpSqrt_domain _ hΨ)
      (by rw [stretchedDisplacement_def]),
    create_apply_eq _ hΨ, stretchedDisplacement_symm, ← weylOp_symm, h]; simp

theorem stretchedDisplacement_create_stretchedDisplacement_symm (σ : ℝ) (ζ : ℂ)
    {Ψ : SymFock ℂ} (hΨ : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) :
    stretchedDisplacement σ ζ
        (create ⟨(stretchedDisplacement σ ζ).symm Ψ,
          mem_create_domain_iff.mpr
            (stretchedDisplacement_symm_mem_numberOpSqrt_domain σ ζ hΨ)⟩) =
      create ⟨Ψ, mem_create_domain_iff.mpr hΨ⟩ - conj (ζ ^ (σ : ℂ)) • Ψ := by
  have h := weylOp_symm_createOp_weylOp (-(ζ ^ (σ : ℂ))) (1 : ℂ) ⟨Ψ, hΨ⟩
  have hsymm : stretchedDisplacement σ ζ = (weylOp (-(ζ ^ (σ : ℂ)))).symm := by
    rw [weylOp_symm, neg_neg, stretchedDisplacement_def]
  rw [create_apply_eq _ (stretchedDisplacement_symm_mem_numberOpSqrt_domain σ ζ hΨ),
    createOp_one_congr _ (weylOp_mem_numberOpSqrt_domain _ hΨ)
      (by rw [stretchedDisplacement_symm]),
    create_apply_eq _ hΨ, hsymm, h]; simp [sub_eq_add_neg]

theorem stretchedDisplacement_comp (σ : ℝ) (ζ η : ℂ) (Ψ : SymFock ℂ) :
    stretchedDisplacement σ ζ (stretchedDisplacement σ η Ψ) =
      Complex.exp
          ((1 / 2 : ℂ) *
            (ζ ^ (σ : ℂ) * conj (η ^ (σ : ℂ)) - conj (ζ ^ (σ : ℂ)) * η ^ (σ : ℂ))) •
        weylOp (ζ ^ (σ : ℂ) + η ^ (σ : ℂ)) Ψ := by
  rw [stretchedDisplacement_def, stretchedDisplacement_def, weylOp_comp_apply]
  congr 2; apply Complex.ext
  · simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  · simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]; ring

theorem inner_stretchedCoherentState_stretchedCoherentState (σ : ℝ) (η ζ : ℂ) :
    ⟪stretchedCoherentState σ η, stretchedCoherentState σ ζ⟫_ℂ =
      Complex.exp
        (-((‖η‖ ^ (2 * σ) : ℝ) : ℂ) / 2 - ((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2 +
          conj (η ^ (σ : ℂ)) * ζ ^ (σ : ℂ)) := by
  rw [stretchedCoherentState_def, stretchedCoherentState_def, inner_coherentState,
    norm_sq_cpow_ofReal, norm_sq_cpow_ofReal]
  congr 1; simp only [RCLike.inner_apply, starRingEnd_apply, Complex.ofReal_add]; ring

/-! ### 4. Matrix Elements and Bateman Generating Function (`eq7.32`, `eq7.33`, `eq7.34`) -/

private lemma eq_of_hasSum_pow_eq {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ x : ℂ, HasSum (fun n : ℕ ↦ a n * x ^ n) (f x))
    (hb : ∀ x : ℂ, HasSum (fun n : ℕ ↦ b n * x ^ n) (f x)) (n : ℕ) : a n = b n := by
  let p (c : ℕ → ℂ) := FormalMultilinearSeries.ofScalars ℂ c
  have fps {c : ℕ → ℂ} (hc : ∀ x : ℂ, HasSum (fun n : ℕ ↦ c n * x ^ n) (f x)) :
      HasFPowerSeriesOnBall f (p c) 0 1 := by
    refine HasFPowerSeriesOnBall.mk ((p c).le_radius_of_tendsto (r := (1 : NNReal)) (l := 0) ?_)
      zero_lt_one fun {y} _ ↦ by
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hc y
    have ht := (hc 1).summable.tendsto_cofinite_zero.norm
    rw [Nat.cofinite_eq_atTop] at ht
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using ht
  have hp := (fps ha).hasFPowerSeriesAt.eq_formalMultilinearSeries (fps hb).hasFPowerSeriesAt
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq] using
    congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n fun _ ↦ (1 : ℂ)) hp

theorem inner_numberState_expVec (m : ℕ) (x : ℂ) :
    ⟪numberState m, expVec x⟫_ℂ = x ^ m / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) := by
  have hsym : symPow m x = (x ^ m) • symPow m (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using symPow_smul m x (1 : ℂ)
  rw [numberState_def, fockNumberVec_def, inner_sectorIncl_left, expVec_apply, inner_smul_right,
    hsym, inner_smul_right, inner_symPow]
  simp [Complex.ofReal_inv, div_eq_mul_inv]
  ring

theorem hasSum_expVec_numberState (x : ℂ) :
    HasSum (fun n : ℕ ↦ (x ^ n / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ)) • numberState n)
      (expVec x) := by
  refine (hasSum_fockNumberVec (expVec x)).congr_fun fun n ↦ ?_
  rw [← numberState_def, inner_numberState_expVec]

private lemma ofReal_norm_sq_eq_mul_conj (α : ℂ) : ((‖α‖ ^ 2 : ℝ) : ℂ) = α * conj α := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

theorem inner_numberState_weylOp_numberState_of_ne_zero {α : ℂ} (hα : α ≠ 0) (m n : ℕ) :
    ⟪numberState m, weylOp α (numberState n)⟫_ℂ =
      ((Real.sqrt ((n ! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) * α ^ ((m : ℤ) - n) *
        Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
        (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun x ↦
    Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2 - conj α * x) * (x + α) ^ m /
      ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ)
  have h1 : ∀ x : ℂ, HasSum
      (fun n : ℕ ↦ (⟪numberState m, weylOp α (numberState n)⟫_ℂ /
        ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ)) * x ^ n) (f x) := fun x ↦ by
    let L : SymFock ℂ →L[ℂ] ℂ :=
      (innerSL ℂ (numberState m)).comp (weylOp α).toLinearIsometry.toContinuousLinearMap
    have hs := (hasSum_expVec_numberState x).mapL L
    have hLx : L (expVec x) = f x := by
      change ⟪numberState m, weylOp α (expVec x)⟫_ℂ = f x
      rw [weylOp_expVec, inner_smul_right, inner_numberState_expVec, RCLike.inner_apply,
        starRingEnd_apply, Complex.star_def, ← neg_div, mul_comm x]
      dsimp only [f]; ring
    rw [hLx] at hs; refine hs.congr_fun fun k ↦ ?_
    change (⟪numberState m, weylOp α (numberState k)⟫_ℂ /
        ((Real.sqrt (k ! : ℝ) : ℝ) : ℂ)) * x ^ k =
      ⟪numberState m, weylOp α ((x ^ k / ((Real.sqrt (k ! : ℝ) : ℝ) : ℂ)) • numberState k)⟫_ℂ
    rw [map_smul, inner_smul_right]; ring
  have h2 : ∀ x : ℂ, HasSum
      (fun k : ℕ ↦
        (((Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) * α ^ ((m : ℤ) - k) *
          Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
          (Polynomial.genLaguerre ℂ ((m : ℂ) - k) k).eval ((‖α‖ ^ 2 : ℝ) : ℂ) /
          ((Real.sqrt (k ! : ℝ) : ℝ) : ℂ)) * x ^ k) (f x) := fun x ↦ by
    have hb := (Polynomial.hasSum_genLaguerre_sub_mul_pow_complex m ((‖α‖ ^ 2 : ℝ) : ℂ)
      (x / α)).mul_left
      (Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * α ^ m / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ))
    have hrhs : Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * α ^ m /
          ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) *
          (Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) * (x / α)) * (1 + x / α) ^ m) = f x := by
      have hpow : α ^ m * (1 + x / α) ^ m = (x + α) ^ m := by
        rw [← mul_pow, mul_add, mul_one, mul_div_cancel₀ x hα, add_comm α x]
      have hexp : -((‖α‖ ^ 2 : ℝ) : ℂ) / 2 + -((‖α‖ ^ 2 : ℝ) : ℂ) * (x / α) =
          -((‖α‖ ^ 2 : ℝ) : ℂ) / 2 - conj α * x := by
        rw [ofReal_norm_sq_eq_mul_conj, neg_mul,
          show α * conj α * (x / α) = conj α * x by field_simp [hα], sub_eq_add_neg]
      calc _ = (Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
            Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) * (x / α))) *
            (α ^ m * (1 + x / α) ^ m) / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) := by ring
        _ = f x := by dsimp only [f]; rw [← Complex.exp_add, hexp, hpow]
    rw [hrhs] at hb; refine hb.congr_fun fun k ↦ ?_
    have hk_ne : ((Real.sqrt (k ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
    have hsqrt : ((Real.sqrt ((k ! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) /
        ((Real.sqrt (k ! : ℝ) : ℝ) : ℂ) = (((Real.sqrt (m ! : ℝ) : ℝ) : ℂ))⁻¹ := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div]; field_simp [hk_ne]
    rw [div_pow, show α ^ ((m : ℤ) - k) = α ^ m / α ^ k by rw [zpow_sub₀ hα, zpow_natCast,
      zpow_natCast], div_eq_mul_inv (Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * α ^ m)
      ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ), ← hsqrt]; ring
  have hn_ne : ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
  exact div_left_inj₀ hn_ne |>.mp (eq_of_hasSum_pow_eq h1 h2 n)

theorem inner_numberState_weylOp_numberState (α : ℂ) {m n : ℕ} (hnm : n ≤ m) :
    ⟪numberState m, weylOp α (numberState n)⟫_ℂ =
      ((Real.sqrt ((n ! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) * α ^ (m - n) *
        Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
        (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hα : α = 0
  · subst hα
    simp only [weylOp_zero, LinearIsometryEquiv.coe_refl, id_eq, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, neg_zero,
      zero_div, Complex.exp_zero, mul_one]
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp [Polynomial.eval_zero_genLaguerre, Ring.choose_natCast,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n ! : ℝ) ≠ 0)]
    · rw [inner_numberState, ite_eq_right_iff.mpr fun h ↦ by omega, zero_pow (by omega),
        mul_zero, zero_mul]
  · have h := inner_numberState_weylOp_numberState_of_ne_zero hα m n
    rwa [← Int.ofNat_sub hnm, zpow_natCast] at h

theorem inner_numberState_weylOp_numberState_of_le (α : ℂ) {m n : ℕ} (hmn : m ≤ n) :
    ⟪numberState m, weylOp α (numberState n)⟫_ℂ =
      ((Real.sqrt ((m ! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ) * (-conj α) ^ (n - m) *
        Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
        (Polynomial.genLaguerre ℂ ((n : ℂ) - m) m).eval ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  have hadj : ⟪numberState m, weylOp α (numberState n)⟫_ℂ =
      conj ⟪numberState n, weylOp (-α) (numberState m)⟫_ℂ := by
    rw [← inner_conj_symm (numberState m) (weylOp α (numberState n)),
      ← (weylOp α).symm.inner_map_map (weylOp α (numberState n)) (numberState m),
      (weylOp α).symm_apply_apply, weylOp_symm]
  have h := inner_numberState_weylOp_numberState (-α) hmn
  rw [norm_neg] at h; rw [hadj, h]
  have hlag : conj ((Polynomial.genLaguerre ℂ ((n : ℂ) - m) m).eval ((‖α‖ ^ 2 : ℝ) : ℂ)) =
      (Polynomial.genLaguerre ℂ ((n : ℂ) - m) m).eval ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    have hhom := (Polynomial.hom_eval₂ (Polynomial.genLaguerre ℂ ((n : ℂ) - m) m)
      (RingHom.id ℂ) (starRingEnd ℂ) ((‖α‖ ^ 2 : ℝ) : ℂ)).symm
    simp only [RingHom.comp_id, ← Polynomial.eval_map, Polynomial.map_genLaguerre, map_sub,
      map_natCast, Complex.conj_ofReal] at hhom
    exact hhom.symm
  simp only [map_mul, map_pow, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀,
    map_ofNat, hlag]

theorem inner_numberState_stretchedDisplacement_numberState (σ : ℝ) (ζ : ℂ) {m n : ℕ}
    (hnm : n ≤ m) :
    ⟪numberState m, stretchedDisplacement σ ζ (numberState n)⟫_ℂ =
      ((Real.sqrt ((n ! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) * (ζ ^ (σ : ℂ)) ^ (m - n) *
        Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) := by
  rw [stretchedDisplacement_def, inner_numberState_weylOp_numberState _ hnm, norm_sq_cpow_ofReal]

theorem inner_numberState_stretchedDisplacement_numberState_of_ne_zero (σ : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) (m n : ℕ) :
    ⟪numberState m, stretchedDisplacement σ ζ (numberState n)⟫_ℂ =
      ((Real.sqrt ((n ! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) * (ζ ^ (σ : ℂ)) ^ ((m : ℤ) - n) *
        Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) := by
  rw [stretchedDisplacement_def,
    inner_numberState_weylOp_numberState_of_ne_zero (cpow_ofReal_ne_zero σ hζ) m n,
    norm_sq_cpow_ofReal]

theorem tsum_genLaguerre_sub_mul_pow_eq (m : ℕ) (x y : ℂ) :
    (∑' n : ℕ, (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval x * y ^ n) =
      Complex.exp (-x * y) * (1 + y) ^ m :=
  Polynomial.tsum_genLaguerre_sub_mul_pow_complex m x y

theorem inner_numberState_stretchedDisplacement_self (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    ⟪numberState n, stretchedDisplacement σ ζ (numberState n)⟫_ℂ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        (Polynomial.genLaguerre ℂ 0 n).eval ((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) := by
  have h := inner_numberState_stretchedDisplacement_numberState σ ζ (m := n) (n := n) le_rfl
  simpa [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n ! : ℝ) ≠ 0)] using h

theorem inner_numberState_stretchedDisplacement_self_eq_laguerre (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    ⟪numberState n, stretchedDisplacement σ ζ (numberState n)⟫_ℂ =
      Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
        ((Polynomial.laguerre n).map (algebraMap ℚ ℂ)).eval ((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) := by
  rw [inner_numberState_stretchedDisplacement_self, Polynomial.genLaguerre_zero_param]

/-! ### 5. Smooth Number Core, Iterated Ladders, and Disentangling (`eq7.25a`–`eq7.26`) -/

/-- The smooth photon-number core `⋂_{r : ℕ} D(N^r)` invariant under `a` and `a†`. -/
def smoothSubmodule : Submodule ℂ (SymFock ℂ) :=
  ⨅ r : ℕ, fockWeightDomain (fun n : ℕ ↦ (n : ℂ) ^ r)

/-- Unfolding lemma for `smoothSubmodule`. -/
theorem smoothSubmodule_def :
    smoothSubmodule = ⨅ r : ℕ, fockWeightDomain (fun n : ℕ ↦ (n : ℂ) ^ r) := by rfl

theorem mem_smoothSubmodule_iff (Ψ : SymFock ℂ) :
    Ψ ∈ smoothSubmodule ↔ ∀ r : ℕ, Ψ ∈ fockWeightDomain (fun n : ℕ ↦ (n : ℂ) ^ r) := by
  simp [smoothSubmodule, Submodule.mem_iInf]

theorem mem_smoothSubmodule_iff_summable (Ψ : SymFock ℂ) :
    Ψ ∈ smoothSubmodule ↔ ∀ r : ℕ, Summable (fun n : ℕ ↦ (n : ℝ) ^ (2 * r) * ‖Ψ n‖ ^ 2) := by
  rw [mem_smoothSubmodule_iff]
  refine forall_congr' fun r ↦ ?_
  rw [mem_fockWeightDomain_iff_summable]
  refine summable_congr fun n ↦ ?_
  rw [norm_pow, Complex.norm_natCast, ← pow_mul, mul_comm r 2]

theorem smoothSubmodule_le_numberOp_domain :
    smoothSubmodule ≤ (numberOp (H := ℂ)).domain := fun Ψ hΨ ↦ by
  rw [mem_numberOp_domain_iff]; simpa using (mem_smoothSubmodule_iff_summable Ψ).mp hΨ 1

theorem smoothSubmodule_le_numberOpSqrt_domain :
    smoothSubmodule ≤ (numberOpSqrt (H := ℂ)).domain :=
  smoothSubmodule_le_numberOp_domain.trans numberOp_domain_le_numberOpSqrt_domain

theorem numberState_mem_smoothSubmodule (n : ℕ) : numberState n ∈ smoothSubmodule := by
  rw [mem_smoothSubmodule_iff, numberState_def, fockNumberVec_def]
  exact fun _ ↦ sectorIncl_mem_fockWeightDomain _ n _

theorem vacuumState_mem_smoothSubmodule : vacuumState ∈ smoothSubmodule :=
  numberState_zero ▸ numberState_mem_smoothSubmodule 0

theorem expVec_mem_smoothSubmodule (g : ℂ) : expVec g ∈ smoothSubmodule := by
  rw [mem_smoothSubmodule_iff]
  intro r
  refine expVec_mem_fockWeightDomain_of_exp_bound (C := 1) (R := (2 : ℝ) ^ r) (fun n ↦ ?_) g
  rw [one_mul, norm_pow, Complex.norm_natCast, ← pow_mul, mul_comm r n, pow_mul]
  exact pow_le_pow_left₀ n.cast_nonneg (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) r

theorem annihilOp_mem_smoothSubmodule {Ψ : SymFock ℂ} (hΨ : Ψ ∈ smoothSubmodule) :
    annihilOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain hΨ⟩ ∈ smoothSubmodule := by
  rw [mem_smoothSubmodule_iff_summable]
  intro r
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr ((mem_smoothSubmodule_iff_summable Ψ).mp hΨ (r + 1)))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (((annihilSector n (1 : ℂ)).le_opNorm
    (Ψ (n + 1))).trans (mul_le_mul_of_nonneg_right (norm_annihilSector_le n 1) (norm_nonneg _))) 2
  rw [mul_pow, norm_one, mul_one, Real.sq_sqrt (by positivity)] at h2
  have han : ‖annihilOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain hΨ⟩ n‖ ^ 2 ≤
      (n + 1 : ℝ) * ‖Ψ (n + 1)‖ ^ 2 :=
    (congrArg (fun x ↦ ‖x‖ ^ 2)
      (annihilOp_apply (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain hΨ⟩ n)).trans_le h2
  have hpow : (n : ℝ) ^ (2 * r) * (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * (r + 1)) := by
    push_cast
    calc (n : ℝ) ^ (2 * r) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (2 * r + 1) := by
          rw [pow_succ]; gcongr; linarith
      _ ≤ ((n : ℝ) + 1) ^ (2 * (r + 1)) :=
          pow_le_pow_right₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by omega)
  exact ((mul_le_mul_of_nonneg_left han (by positivity)).trans_eq (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))

theorem createOp_mem_smoothSubmodule {Ψ : SymFock ℂ} (hΨ : Ψ ∈ smoothSubmodule) :
    createOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain hΨ⟩ ∈ smoothSubmodule := by
  rw [mem_smoothSubmodule_iff_summable]
  intro r
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((((mem_smoothSubmodule_iff_summable Ψ).mp hΨ (r + 1)).add
      (by simpa using (mem_smoothSubmodule_iff_summable Ψ).mp hΨ 0)).mul_left
      ((2 : ℝ) ^ (2 * r + 1)))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (((createSector n (1 : ℂ)).le_opNorm
    (Ψ n)).trans (mul_le_mul_of_nonneg_right (norm_createSector_le n 1) (norm_nonneg _))) 2
  rw [mul_pow, norm_one, mul_one, Real.sq_sqrt (by positivity)] at h2
  have hcr : ‖createOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain hΨ⟩ (n + 1)‖ ^ 2 ≤
      (n + 1 : ℝ) * ‖Ψ n‖ ^ 2 :=
    (congrArg (fun x ↦ ‖x‖ ^ 2)
      (createOp_apply_succ (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain hΨ⟩ n)).trans_le h2
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (2 * r + 1) ≤
      (2 : ℝ) ^ (2 * r + 1) * ((n : ℝ) ^ (2 * (r + 1)) + 1) := by
    push_cast
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa [zero_pow (by omega : 2 * (r + 1) ≠ 0)] using
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * r + 1)
    · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      calc ((n : ℝ) + 1) ^ (2 * r + 1) ≤ (2 : ℝ) ^ (2 * r + 1) * (n : ℝ) ^ (2 * r + 1) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (2 : ℝ) ^ (2 * r + 1) * ((n : ℝ) ^ (2 * (r + 1)) + 1) :=
            mul_le_mul_of_nonneg_left
              ((pow_le_pow_right₀ h1 (by omega : 2 * r + 1 ≤ 2 * (r + 1))).trans (by linarith))
              (by positivity)
  calc ((n + 1 : ℕ) : ℝ) ^ (2 * r) *
        ‖createOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain hΨ⟩ (n + 1)‖ ^ 2
      ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * r) * ((n + 1 : ℝ) * ‖Ψ n‖ ^ 2) := by gcongr
    _ = ((n + 1 : ℕ) : ℝ) ^ (2 * r + 1) * ‖Ψ n‖ ^ 2 := by push_cast; ring
    _ ≤ (2 : ℝ) ^ (2 * r + 1) * ((n : ℝ) ^ (2 * (r + 1)) + 1) * ‖Ψ n‖ ^ 2 := by gcongr
    _ = (2 : ℝ) ^ (2 * r + 1) * ((n : ℝ) ^ (2 * (r + 1)) * ‖Ψ n‖ ^ 2 + ‖Ψ n‖ ^ 2) := by ring

/-- Annihilation operator restricted to `smoothSubmodule`. -/
def annihilSmooth : smoothSubmodule →ₗ[ℂ] smoothSubmodule where
  toFun Ψ := ⟨annihilOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩,
    annihilOp_mem_smoothSubmodule Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| (annihilOp (1 : ℂ)).map_add
    ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩
    ⟨Φ, smoothSubmodule_le_numberOpSqrt_domain Φ.2⟩
  map_smul' c Ψ := Subtype.ext <| (annihilOp (1 : ℂ)).map_smul c
    ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩

/-- Creation operator restricted to `smoothSubmodule`. -/
def createSmooth : smoothSubmodule →ₗ[ℂ] smoothSubmodule where
  toFun Ψ := ⟨createOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩,
    createOp_mem_smoothSubmodule Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| (createOp (1 : ℂ)).map_add
    ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩
    ⟨Φ, smoothSubmodule_le_numberOpSqrt_domain Φ.2⟩
  map_smul' c Ψ := Subtype.ext <| (createOp (1 : ℂ)).map_smul c
    ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩

@[simp]
theorem coe_annihilSmooth (Ψ : smoothSubmodule) :
    (annihilSmooth Ψ : SymFock ℂ) =
      annihilOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := by rfl

@[simp]
theorem coe_createSmooth (Ψ : smoothSubmodule) :
    (createSmooth Ψ : SymFock ℂ) =
      createOp (1 : ℂ) ⟨Ψ, smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := by rfl

/-- `k`-th iterate `a^k` of the annihilation operator on `smoothSubmodule`. -/
def annihilIter (k : ℕ) : smoothSubmodule →ₗ[ℂ] smoothSubmodule := annihilSmooth ^ k

/-- Unfolding lemma for `annihilIter`. -/
theorem annihilIter_def (k : ℕ) : annihilIter k = annihilSmooth ^ k := by rfl

/-- `k`-th iterate `(a†)^k` of the creation operator on `smoothSubmodule`. -/
def createIter (k : ℕ) : smoothSubmodule →ₗ[ℂ] smoothSubmodule := createSmooth ^ k

/-- Unfolding lemma for `createIter`. -/
theorem createIter_def (k : ℕ) : createIter k = createSmooth ^ k := by rfl

@[simp]
theorem annihilIter_zero (Ψ : smoothSubmodule) : annihilIter 0 Ψ = Ψ :=
  by rw [annihilIter, pow_zero, one_apply_eq_self]

@[simp]
theorem annihilIter_succ (k : ℕ) (Ψ : smoothSubmodule) :
    annihilIter (k + 1) Ψ = annihilSmooth (annihilIter k Ψ) :=
  by rw [annihilIter, annihilIter, pow_succ', mul_apply_eq_comp]

@[simp]
theorem createIter_zero (Ψ : smoothSubmodule) : createIter 0 Ψ = Ψ :=
  by rw [createIter, pow_zero, one_apply_eq_self]

@[simp]
theorem createIter_succ (k : ℕ) (Ψ : smoothSubmodule) :
    createIter (k + 1) Ψ = createSmooth (createIter k Ψ) :=
  by rw [createIter, createIter, pow_succ', mul_apply_eq_comp]

private lemma annihilOp_numberState_zero :
    annihilOp (1 : ℂ) ⟨numberState 0, numberState_mem_numberOpSqrt_domain 0⟩ = 0 := by
  rw [annihilOp_one_congr _ (fockNumberVec_mem_numberOpSqrt_domain 0) (numberState_def 0),
    annihilOp_fockNumberVec_zero]

private lemma annihilOp_numberState_succ (n : ℕ) :
    annihilOp (1 : ℂ) ⟨numberState (n + 1), numberState_mem_numberOpSqrt_domain (n + 1)⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • numberState n := by
  rw [annihilOp_one_congr _ (fockNumberVec_mem_numberOpSqrt_domain (n + 1))
    (numberState_def (n + 1)), annihilOp_fockNumberVec_succ, ← numberState_def]

private lemma createOp_numberState (n : ℕ) :
    createOp (1 : ℂ) ⟨numberState n, numberState_mem_numberOpSqrt_domain n⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • numberState (n + 1) := by
  rw [createOp_one_congr _ (fockNumberVec_mem_numberOpSqrt_domain n) (numberState_def n),
    createOp_fockNumberVec, ← numberState_def]

theorem inner_numberState_annihilIter (m j : ℕ) (Ψ : smoothSubmodule) :
    ⟪numberState m, (annihilIter j Ψ : SymFock ℂ)⟫_ℂ =
      ((Real.sqrt (((m + j)! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) *
        ⟪numberState (m + j), (Ψ : SymFock ℂ)⟫_ℂ := by
  induction j generalizing m with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m ! : ℝ) ≠ 0)]
  | succ j ih =>
    rw [annihilIter_succ, coe_annihilSmooth]
    have h1 : ⟪numberState m, annihilOp (1 : ℂ)
        ⟨(annihilIter j Ψ : SymFock ℂ),
          smoothSubmodule_le_numberOpSqrt_domain (annihilIter j Ψ).2⟩⟫_ℂ =
        ⟪createOp (1 : ℂ) ⟨numberState m, numberState_mem_numberOpSqrt_domain m⟩,
          (annihilIter j Ψ : SymFock ℂ)⟫_ℂ := by
      have hadj := inner_annihilOp_eq_inner_createOp (1 : ℂ)
        ⟨(annihilIter j Ψ : SymFock ℂ),
          smoothSubmodule_le_numberOpSqrt_domain (annihilIter j Ψ).2⟩
        ⟨numberState m, numberState_mem_numberOpSqrt_domain m⟩
      exact (inner_conj_symm _ _).symm.trans ((congrArg conj hadj).trans (inner_conj_symm _ _))
    rw [h1, createOp_numberState, inner_smul_left, Complex.conj_ofReal, ih (m + 1), ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2
    · rw [show m + (j + 1) = m + 1 + j by omega, Nat.factorial_succ m, Nat.cast_mul]
      congr 1; push_cast; field_simp [(by positivity : (m + 1 : ℝ) ≠ 0)]
    · rw [show m + (j + 1) = m + 1 + j by omega]

theorem inner_numberState_createIter (m k : ℕ) (Ψ : smoothSubmodule) :
    ⟪numberState m, (createIter k Ψ : SymFock ℂ)⟫_ℂ =
      if k ≤ m then
        ((Real.sqrt ((m ! : ℝ) / ((m - k)! : ℝ)) : ℝ) : ℂ) *
          ⟪numberState (m - k), (Ψ : SymFock ℂ)⟫_ℂ
      else 0 := by
  induction k generalizing m with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m ! : ℝ) ≠ 0)]
  | succ k ih =>
    rw [createIter_succ, coe_createSmooth]
    have hadj : ⟪numberState m, createOp (1 : ℂ)
        ⟨(createIter k Ψ : SymFock ℂ),
          smoothSubmodule_le_numberOpSqrt_domain (createIter k Ψ).2⟩⟫_ℂ =
        ⟪annihilOp (1 : ℂ) ⟨numberState m, numberState_mem_numberOpSqrt_domain m⟩,
          (createIter k Ψ : SymFock ℂ)⟫_ℂ :=
      (inner_annihilOp_eq_inner_createOp (1 : ℂ)
        ⟨numberState m, numberState_mem_numberOpSqrt_domain m⟩
        ⟨(createIter k Ψ : SymFock ℂ),
          smoothSubmodule_le_numberOpSqrt_domain (createIter k Ψ).2⟩).symm
    cases m with
    | zero => rw [hadj, annihilOp_numberState_zero, inner_zero_left]; simp
    | succ m =>
      rw [hadj, annihilOp_numberState_succ, inner_smul_left, Complex.conj_ofReal, ih m]
      by_cases hkm : k ≤ m
      · have hk1 : k + 1 ≤ m + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hkm).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hk1).elim),
          ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        congr 2
        · rw [Nat.factorial_succ m, Nat.cast_mul, Nat.add_sub_add_right]
          congr 1; push_cast; ring
        · rw [Nat.add_sub_add_right]
      · simp [hkm]

theorem annihilIter_numberState (j n : ℕ) :
    (annihilIter j ⟨numberState n, numberState_mem_smoothSubmodule n⟩ : SymFock ℂ) =
      if j ≤ n then
        ((Real.sqrt ((n ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) • numberState (n - j)
      else 0 := by
  refine eq_of_inner_fockNumberVec fun m ↦ ?_
  rw [← numberState_def, inner_numberState_annihilIter]
  by_cases hjn : j ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hjn).elim, inner_smul_right, inner_numberState,
      inner_numberState]
    by_cases hmj : m + j = n
    · have hm : m = n - j := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hmj).elim), ite_eq_left_iff.mpr (fun h ↦ (h hm).elim),
        mul_one, mul_one, hmj, hm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hmj h).elim),
        ite_eq_right_iff.mpr (fun h ↦ ((by omega : m ≠ n - j) h).elim), mul_zero, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hjn h).elim, inner_zero_right, inner_numberState,
      ite_eq_right_iff.mpr fun h ↦ (hjn (by omega : j ≤ n)).elim, mul_zero]

theorem createIter_numberState (k n : ℕ) :
    (createIter k ⟨numberState n, numberState_mem_smoothSubmodule n⟩ : SymFock ℂ) =
      ((Real.sqrt (((n + k)! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ) • numberState (n + k) := by
  refine eq_of_inner_fockNumberVec fun m ↦ ?_
  rw [← numberState_def, inner_numberState_createIter, inner_smul_right, inner_numberState]
  by_cases hkm : k ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hkm).elim, inner_numberState]
    by_cases hmnk : m = n + k
    · subst hmnk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ ((by omega : m - k ≠ n) h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hmnk h).elim, mul_zero, mul_zero]
  · rw [inner_numberState, ite_eq_right_iff.mpr fun h ↦ (hkm h).elim,
      ite_eq_right_iff.mpr fun h ↦ ((by omega : m ≠ n + k) h).elim, mul_zero]

theorem annihilIter_expVec (j : ℕ) (g : ℂ) :
    (annihilIter j ⟨expVec g, expVec_mem_smoothSubmodule g⟩ : SymFock ℂ) = g ^ j • expVec g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 : annihilOp (1 : ℂ) ⟨g ^ j • expVec g,
        Submodule.smul_mem _ _ (expVec_mem_numberOpSqrt_domain g)⟩ =
        g ^ j • annihilOp (1 : ℂ) ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ :=
      (annihilOp (1 : ℂ)).map_smul (g ^ j) ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩
    rw [annihilIter_succ, coe_annihilSmooth,
      annihilOp_one_congr _ (Submodule.smul_mem _ _ (expVec_mem_numberOpSqrt_domain g)) ih, h2,
      annihilOp_expVec, RCLike.inner_apply, map_one, mul_one, smul_smul, ← pow_succ]

private lemma factorial_add_eq_choose (a b : ℕ) :
    ((a + b)! : ℝ) = ((a + b).choose b : ℝ) * (b ! : ℝ) * (a ! : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
  rw [Nat.add_sub_cancel] at h
  exact_mod_cast h.symm

private lemma tsum_shift_eq_of_zero {f : ℕ → ℝ} (k : ℕ) (h0 : ∀ m < k, f m = 0)
    (hs : Summable fun m ↦ f (m + k)) : (∑' m : ℕ, f m) = ∑' m : ℕ, f (m + k) := by
  have h := ((summable_nat_add_iff (f := f) k).mp hs).hasSum
  rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero fun m hm ↦ h0 m (Finset.mem_range.mp hm),
    sub_zero] at h
  exact h.tsum_eq.symm

private lemma summable_const_mul_pow_div_sqrt_factorial (C r : ℝ) (hr : 0 ≤ r)
    {u : ℕ → SymFock ℂ}
    (hu : ∀ k : ℕ, ‖u k‖ ≤ C * r ^ k * Real.sqrt ((2 : ℝ) ^ k * (k ! : ℝ)) / (k ! : ℝ)) :
    Summable (fun k : ℕ ↦ ‖u k‖) := by
  let R : ℝ := 2 * (Real.sqrt 2 * r)
  obtain ⟨M, hM⟩ :=
    (Real.summable_pow_div_factorial (R ^ 2)).tendsto_atTop_zero.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hu k).trans ?_)
    ((summable_geometric_two).mul_left (|C| * Real.sqrt M))
  have hk_rt : Real.sqrt (k ! : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
  have h2k : Real.sqrt ((2 : ℝ) ^ k * (k ! : ℝ)) / (k ! : ℝ) =
      (Real.sqrt 2) ^ k / Real.sqrt (k ! : ℝ) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _),
      ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hsq : (R ^ k / Real.sqrt (k ! : ℝ)) ^ 2 ≤ M := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm k 2, pow_mul]
    exact hM ⟨k, rfl⟩
  have hrt := Real.le_sqrt_of_sq_le hsq
  calc C * r ^ k * Real.sqrt ((2 : ℝ) ^ k * (k ! : ℝ)) / (k ! : ℝ)
      = C * (R ^ k / Real.sqrt (k ! : ℝ)) * (1 / 2 : ℝ) ^ k := by
          rw [mul_div_assoc, h2k]; dsimp only [R]
          rw [mul_pow, mul_pow, div_pow, one_pow]; field_simp [hk_rt]
    _ ≤ |C| * Real.sqrt M * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_abs_self C) hrt (by positivity) (abs_nonneg C)) (by positivity)

private lemma norm_createIter_expVec_le (k : ℕ) (g : ℂ) :
    ‖(createIter k ⟨expVec g, expVec_mem_smoothSubmodule g⟩ : SymFock ℂ)‖ ≤
      Real.exp (‖g‖ ^ 2) * Real.sqrt ((2 : ℝ) ^ k * (k ! : ℝ)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← tsum_norm_sq_inner_fockNumberVec,
    ← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (sq_nonneg _)]
  simp_rw [← numberState_def]
  refine Real.sqrt_le_sqrt ?_
  let f := fun m : ℕ ↦ ‖⟪numberState m,
    (createIter k ⟨expVec g, expVec_mem_smoothSubmodule g⟩ : SymFock ℂ)⟫_ℂ‖ ^ 2
  have hzero : ∀ m < k, f m = 0 := fun m hm ↦ by
    dsimp only [f]; rw [inner_numberState_createIter, ite_eq_right_iff.mpr fun h ↦ by omega]; simp
  have hpos : ∀ m : ℕ, f (m + k) =
      ((m + k).choose k : ℝ) * (k ! : ℝ) * (‖g‖ ^ 2) ^ m / (m ! : ℝ) := fun m ↦ by
    dsimp only [f]
    rw [inner_numberState_createIter, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left k m) h,
      Nat.add_sub_cancel, inner_numberState_expVec, norm_mul, norm_div, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (Nat.cast_nonneg _), norm_pow, ← pow_mul, mul_comm m 2, pow_mul,
      factorial_add_eq_choose m k]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  have hexp_s : Summable (fun m : ℕ ↦
      ((2 : ℝ) ^ k * (k ! : ℝ)) * ((2 * ‖g‖ ^ 2) ^ m / (m ! : ℝ))) :=
    (Real.summable_pow_div_factorial (2 * ‖g‖ ^ 2)).mul_left _
  have hterm : ∀ m : ℕ, f (m + k) ≤ ((2 : ℝ) ^ k * (k ! : ℝ)) * ((2 * ‖g‖ ^ 2) ^ m / (m ! : ℝ)) :=
    fun m ↦ by
      rw [hpos m]
      have h2 : ((m + k).choose k : ℝ) ≤ (2 : ℝ) ^ (m + k) :=
        by exact_mod_cast Nat.choose_le_two_pow (m + k) k
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
        (by positivity)) (by positivity)) (by positivity)).trans_eq
        (by rw [pow_add, mul_pow]; ring)
  have hs_m : Summable (fun m : ℕ ↦ f (m + k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hexp_s
  rw [tsum_shift_eq_of_zero k hzero hs_m]
  calc ∑' m : ℕ, f (m + k)
      ≤ ∑' m : ℕ, ((2 : ℝ) ^ k * (k ! : ℝ)) * ((2 * ‖g‖ ^ 2) ^ m / (m ! : ℝ)) :=
        hs_m.tsum_le_tsum hterm hexp_s
    _ = (2 : ℝ) ^ k * (k ! : ℝ) * Real.exp (2 * ‖g‖ ^ 2) := by
        rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (2 * ‖g‖ ^ 2)).tsum_eq,
          Real.exp_eq_exp_ℝ]
    _ = (Real.exp (‖g‖ ^ 2)) ^ 2 * ((2 : ℝ) ^ k * (k ! : ℝ)) := by
        rw [pow_two (Real.exp _), ← Real.exp_add, ← two_mul]; ring

theorem weylOp_expVec_eq_normalOrdered_tsum (α g : ℂ) :
    HasSum
      (fun k : ℕ ↦
        (Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2 - conj α * g) * α ^ k / (k ! : ℂ)) •
          (createIter k ⟨expVec g, expVec_mem_smoothSubmodule g⟩ : SymFock ℂ))
      (weylOp α (expVec g)) := by
  let C : ℂ := Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2 - conj α * g)
  let u : ℕ → SymFock ℂ := fun k ↦
    (C * α ^ k / (k ! : ℂ)) • (createIter k ⟨expVec g, expVec_mem_smoothSubmodule g⟩ : SymFock ℂ)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖u k‖) := by
    refine summable_const_mul_pow_div_sqrt_factorial (‖C‖ * Real.exp (‖g‖ ^ 2)) ‖α‖
      (norm_nonneg α) fun k ↦ ?_
    dsimp only [u]; rw [norm_smul, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (norm_createIter_expVec_le k g) (by positivity)).trans_eq
      (by ring)
  have hu_sum : HasSum u (∑' k : ℕ, u k) := hnorm_sum.of_norm.hasSum
  have heq : (∑' k : ℕ, u k) = weylOp α (expVec g) := by
    refine eq_of_inner_fockNumberVec fun m ↦ ?_
    rw [← numberState_def]
    have hL := hu_sum.mapL (innerSL ℂ (numberState m))
    change HasSum (fun k : ℕ ↦ ⟪numberState m, u k⟫_ℂ) ⟪numberState m, ∑' k : ℕ, u k⟫_ℂ at hL
    rw [← hL.tsum_eq]
    have hfin : (∑' k : ℕ, ⟪numberState m, u k⟫_ℂ) =
        ∑ k ∈ Finset.range (m + 1), ⟪numberState m, u k⟫_ℂ :=
      tsum_eq_sum fun k hk ↦ by
        have hmk : ¬ k ≤ m := by rw [Finset.mem_range, not_lt] at hk; omega
        dsimp only [u]; rw [inner_smul_right, inner_numberState_createIter,
          ite_eq_right_iff.mpr fun h ↦ (hmk h).elim, mul_zero]
    rw [hfin, weylOp_expVec, inner_smul_right, inner_numberState_expVec, RCLike.inner_apply,
      starRingEnd_apply, Complex.star_def, ← neg_div, mul_comm g]
    have hterm : ∀ k ∈ Finset.range (m + 1), ⟪numberState m, u k⟫_ℂ =
        C / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) * ((m.choose k : ℂ) * α ^ k * g ^ (m - k)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [u]
      rw [inner_smul_right, inner_numberState_createIter,
        ite_eq_left_iff.mpr fun h ↦ (h hkm).elim, inner_numberState_expVec,
        Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div]
      have hrt (r : ℕ) : ((Real.sqrt (r ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos r))).ne'
      have hsq (r : ℕ) : ((Real.sqrt (r ! : ℝ) : ℝ) : ℂ) ^ 2 = (r ! : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      have hm_c : (m ! : ℂ) = (m.choose k : ℂ) * (k ! : ℂ) * ((m - k)! : ℂ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkm).symm
      have hfac : ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) / ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ) /
          ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ) / (k ! : ℂ) =
          (m.choose k : ℂ) / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) := by
        rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (hrt m)]
        have h1 : ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) / ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ) /
            ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ) * ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) =
            ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) ^ 2 /
              ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ) ^ 2 := by
          field_simp [hrt (m - k)]
        rw [h1, hsq m, hsq (m - k), hm_c]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))]
      rw [show C * α ^ k / (k ! : ℂ) * (((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) /
          ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ) *
          (g ^ (m - k) / ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ))) =
          C * (((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) / ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ) /
            ((Real.sqrt ((m - k)! : ℝ) : ℝ) : ℂ) / (k ! : ℂ)) * α ^ k * g ^ (m - k) by ring,
        hfac]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      show (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * α ^ k * g ^ (m - k)) =
        (g + α) ^ m from by
        rw [add_comm g α, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    dsimp only [C]; ring
  rwa [heq] at hu_sum

theorem stretchedDisplacement_expVec_eq_normalOrdered_tsum (σ : ℝ) (ζ g : ℂ) :
    HasSum
      (fun k : ℕ ↦
        (Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2 - conj (ζ ^ (σ : ℂ)) * g) *
          (ζ ^ (σ : ℂ)) ^ k / (k ! : ℂ)) •
          (createIter k ⟨expVec g, expVec_mem_smoothSubmodule g⟩ : SymFock ℂ))
      (stretchedDisplacement σ ζ (expVec g)) := by
  simpa only [stretchedDisplacement_def, norm_sq_cpow_ofReal] using
    weylOp_expVec_eq_normalOrdered_tsum (ζ ^ (σ : ℂ)) g

private lemma norm_createIter_numberState_le (k m : ℕ) :
    ‖(createIter k ⟨numberState m, numberState_mem_smoothSubmodule m⟩ : SymFock ℂ)‖ ≤
      Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt ((2 : ℝ) ^ k * (k ! : ℝ)) := by
  rw [createIter_numberState, norm_smul, norm_numberState, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [factorial_add_eq_choose m k,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  have h2 : ((m + k).choose k : ℝ) ≤ (2 : ℝ) ^ (m + k) :=
    by exact_mod_cast Nat.choose_le_two_pow (m + k) k
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by rw [pow_add]; ring)

private lemma createIter_annihilIter_numberState (k j n : ℕ) (hjn : j ≤ n) :
    (createIter k (annihilIter j ⟨numberState n, numberState_mem_smoothSubmodule n⟩) :
      SymFock ℂ) =
      ((Real.sqrt ((n ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) •
        (createIter k ⟨numberState (n - j), numberState_mem_smoothSubmodule (n - j)⟩ :
          SymFock ℂ) := by
  have h : annihilIter j ⟨numberState n, numberState_mem_smoothSubmodule n⟩ =
      ((Real.sqrt ((n ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) •
        ⟨numberState (n - j), numberState_mem_smoothSubmodule (n - j)⟩ := Subtype.ext (by
    simpa [ite_eq_left_iff.mpr fun hn ↦ (hn hjn).elim] using annihilIter_numberState j n)
  rw [h, map_smul, Submodule.coe_smul]

private lemma sqrt_factorial_ratio_choose {a b s : ℕ} (hba : b ≤ a) (hsb : s ≤ b) :
    ((Real.sqrt ((b ! : ℝ) / ((b - s)! : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt ((a ! : ℝ) / ((b - s)! : ℝ)) : ℝ) : ℂ) /
      ((s ! : ℂ) * (((a - b + s)! : ℕ) : ℂ)) =
      ((Real.sqrt ((b ! : ℝ) / (a ! : ℝ)) : ℝ) : ℂ) * ((a.choose (b - s) : ℂ) / (s ! : ℂ)) := by
  have hrt : Real.sqrt ((b ! : ℝ) / ((b - s)! : ℝ)) * Real.sqrt ((a ! : ℝ) / ((b - s)! : ℝ)) =
      Real.sqrt ((b ! : ℝ) / (a ! : ℝ)) * ((a ! : ℝ) / ((b - s)! : ℝ)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - s))]
  have hch : (a ! : ℂ) = (a.choose (b - s) : ℂ) * ((b - s)! : ℂ) * (((a - b + s)! : ℕ) : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : b - s ≤ a)
    rw [show a - (b - s) = a - b + s by omega] at h; exact_mod_cast h.symm
  rw [← Complex.ofReal_mul, hrt, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, hch]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - s)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a - b + s))]

theorem weylOp_numberState_eq_normalOrdered_tsum (α : ℂ) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        (Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * α ^ k / (k ! : ℂ)) •
          (createIter k (∑ j ∈ Finset.range (n + 1), ((-conj α) ^ j / (j ! : ℂ)) •
            annihilIter j ⟨numberState n, numberState_mem_smoothSubmodule n⟩) : SymFock ℂ))
      (weylOp α (numberState n)) := by
  let Φ : smoothSubmodule := ∑ j ∈ Finset.range (n + 1),
    ((-conj α) ^ j / (j ! : ℂ)) • annihilIter j ⟨numberState n, numberState_mem_smoothSubmodule n⟩
  let E : ℂ := Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2)
  let u : ℕ → SymFock ℂ := fun k ↦ (E * α ^ k / (k ! : ℂ)) • (createIter k Φ : SymFock ℂ)
  have hΦ_cr : ∀ k : ℕ, (createIter k Φ : SymFock ℂ) = ∑ j ∈ Finset.range (n + 1),
      ((-conj α) ^ j / (j ! : ℂ)) • ((Real.sqrt ((n ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) •
        ((Real.sqrt (((n - j + k)! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) •
        numberState (n - j + k) := fun k ↦ by
    dsimp only [Φ]; rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_smul, Submodule.coe_smul,
      createIter_annihilIter_numberState k j n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      createIter_numberState]
  let B : ℝ := ∑ j ∈ Finset.range (n + 1),
    ‖(-conj α) ^ j / (j ! : ℂ)‖ * Real.sqrt ((n ! : ℝ) / ((n - j)! : ℝ)) *
      Real.sqrt ((2 : ℝ) ^ (n - j))
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖u k‖) := by
    refine summable_const_mul_pow_div_sqrt_factorial (‖E‖ * B) ‖α‖ (norm_nonneg α) fun k ↦ ?_
    have hcr_bd : ‖(createIter k Φ : SymFock ℂ)‖ ≤ B * Real.sqrt ((2 : ℝ) ^ k * (k ! : ℝ)) := by
      dsimp only [Φ]; rw [map_sum, Submodule.coe_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_smul, Submodule.coe_smul, norm_smul, createIter_annihilIter_numberState k j n hjn,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_createIter_numberState_le k (n - j)) (Real.sqrt_nonneg _))
        (norm_nonneg _)).trans_eq (by ring)
    dsimp only [u]; rw [norm_smul, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hcr_bd (by positivity)).trans_eq (by ring)
  have hu_sum : HasSum u (∑' k : ℕ, u k) := hnorm_sum.of_norm.hasSum
  have heq : (∑' k : ℕ, u k) = weylOp α (numberState n) := by
    refine eq_of_inner_fockNumberVec fun m ↦ ?_
    rw [← numberState_def]
    have hL := hu_sum.mapL (innerSL ℂ (numberState m))
    change HasSum (fun k : ℕ ↦ ⟪numberState m, u k⟫_ℂ) ⟪numberState m, ∑' k : ℕ, u k⟫_ℂ at hL
    rw [← hL.tsum_eq]
    have hfin : (∑' k : ℕ, ⟪numberState m, u k⟫_ℂ) =
        ∑ k ∈ Finset.range (m + 1), ⟪numberState m, u k⟫_ℂ :=
      tsum_eq_sum fun k hk ↦ by
        have hmk : ¬ k ≤ m := by rw [Finset.mem_range, not_lt] at hk; omega
        dsimp only [u]; rw [inner_smul_right, inner_numberState_createIter,
          ite_eq_right_iff.mpr fun h ↦ (hmk h).elim, mul_zero]
    have hexp : (∑ k ∈ Finset.range (m + 1), ⟪numberState m, u k⟫_ℂ) =
        ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1), if n - j + k = m then
          E * α ^ k / (k ! : ℂ) * ((-conj α) ^ j / (j ! : ℂ)) *
            ((Real.sqrt ((n ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt ((m ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [u]; rw [hΦ_cr k, inner_smul_right, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_smul_right, inner_smul_right, inner_numberState]
      by_cases hm : m = n - j + k
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hm.symm).elim), ← hm]; ring
      · simp [hm, Ne.symm hm]
    rw [hfin, hexp]
    by_cases hnm : n ≤ m
    · rw [Finset.sum_comm, inner_numberState_weylOp_numberState α hnm, Polynomial.genLaguerre_def,
        Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkm : m - n + j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (m - n + j)
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk (by omega)).elim)
        (fun h ↦ (h hkm).elim), ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
      have hpow : (-conj α) ^ j * α ^ (m - n + j) =
          α ^ (m - n) * (-1 : ℂ) ^ j * ((‖α‖ ^ 2 : ℝ) : ℂ) ^ j := by
        rw [ofReal_norm_sq_eq_mul_conj, neg_eq_neg_one_mul, mul_pow, pow_add]; ring
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        sub_add_cancel, Ring.choose_natCast]
      have hrat := sqrt_factorial_ratio_choose (s := j) hnm hjn
      have hre : E * α ^ (m - n + j) / ((m - n + j)! : ℂ) * ((-conj α) ^ j / (j ! : ℂ)) *
          ((Real.sqrt ((n ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((m ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) =
          E * ((-conj α) ^ j * α ^ (m - n + j)) *
            (((Real.sqrt ((n ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt ((m ! : ℝ) / ((n - j)! : ℝ)) : ℝ) : ℂ) /
              ((j ! : ℂ) * ((m - n + j)! : ℂ))) := by ring
      rw [hre, hpow, hrat]; dsimp only [E]; ring
    · have hmn : m ≤ n := by omega
      rw [inner_numberState_weylOp_numberState_of_le α hmn, Polynomial.genLaguerre_def,
        Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hjn : n - m + k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (n - m + k)
        (fun j hjmem hj ↦ ite_eq_right_iff.mpr fun h ↦
          (hj (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem); omega)).elim)
        (fun h ↦ (h hjn).elim), ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
      have hpow : (-conj α) ^ (n - m + k) * α ^ k =
          (-conj α) ^ (n - m) * (-1 : ℂ) ^ k * ((‖α‖ ^ 2 : ℝ) : ℂ) ^ k := by
        rw [ofReal_norm_sq_eq_mul_conj, pow_add, neg_eq_neg_one_mul (conj α), mul_pow]; ring
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        sub_add_cancel, Ring.choose_natCast]
      have hrat := sqrt_factorial_ratio_choose (s := k) hmn hkm
      have hre : E * α ^ k / (k ! : ℂ) * ((-conj α) ^ (n - m + k) / ((n - m + k)! : ℂ)) *
          ((Real.sqrt ((n ! : ℝ) / ((m - k)! : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((m ! : ℝ) / ((m - k)! : ℝ)) : ℝ) : ℂ) =
          E * ((-conj α) ^ (n - m + k) * α ^ k) *
            (((Real.sqrt ((m ! : ℝ) / ((m - k)! : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt ((n ! : ℝ) / ((m - k)! : ℝ)) : ℝ) : ℂ) /
              ((k ! : ℂ) * ((n - m + k)! : ℂ))) := by ring
      rw [show n - (n - m + k) = m - k by omega, hre, hpow, hrat]; dsimp only [E]; ring
  rwa [heq] at hu_sum

theorem stretchedDisplacement_numberState_eq_normalOrdered_tsum (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        (Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) * (ζ ^ (σ : ℂ)) ^ k / (k ! : ℂ)) •
          (createIter k (∑ j ∈ Finset.range (n + 1),
            ((-conj (ζ ^ (σ : ℂ))) ^ j / (j ! : ℂ)) •
              annihilIter j ⟨numberState n, numberState_mem_smoothSubmodule n⟩) : SymFock ℂ))
      (stretchedDisplacement σ ζ (numberState n)) := by
  simpa only [stretchedDisplacement_def, norm_sq_cpow_ofReal] using
    weylOp_numberState_eq_normalOrdered_tsum (ζ ^ (σ : ℂ)) n

theorem stretchedCoherentState_eq_normalOrdered_vacuum (σ : ℝ) (ζ : ℂ) :
    HasSum
      (fun k : ℕ ↦
        (Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) * (ζ ^ (σ : ℂ)) ^ k / (k ! : ℂ)) •
          (createIter k ⟨vacuumState, vacuumState_mem_smoothSubmodule⟩ : SymFock ℂ))
      (stretchedCoherentState σ ζ) := by
  have h := stretchedDisplacement_numberState_eq_normalOrdered_tsum σ ζ 0
  rw [show stretchedDisplacement σ ζ (numberState 0) = stretchedCoherentState σ ζ by
    rw [numberState_zero, stretchedDisplacement_vacuum]] at h
  have hv : (⟨numberState 0, numberState_mem_smoothSubmodule 0⟩ : smoothSubmodule) =
      ⟨vacuumState, vacuumState_mem_smoothSubmodule⟩ := Subtype.ext numberState_zero
  exact h.congr_fun fun k ↦ by
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, annihilIter_zero, hv]

theorem hasSum_createIter_expVec (α g : ℂ) :
    HasSum
      (fun k : ℕ ↦ (α ^ k / (k ! : ℂ)) •
        (createIter k ⟨expVec g, expVec_mem_smoothSubmodule g⟩ : SymFock ℂ))
      (expVec (g + α)) := by
  let E : ℂ := Complex.exp (((‖α‖ ^ 2 : ℝ) : ℂ) / 2 + conj α * g)
  have h1 : E * Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2 - conj α * g) = 1 := by
    dsimp only [E]; rw [← Complex.exp_add, show ((‖α‖ ^ 2 : ℝ) : ℂ) / 2 + conj α * g +
      (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2 - conj α * g) = 0 by ring, Complex.exp_zero]
  have h := (weylOp_expVec_eq_normalOrdered_tsum α g).const_smul E
  have hrhs : E • weylOp α (expVec g) = expVec (g + α) := by
    rw [weylOp_expVec, smul_smul, RCLike.inner_apply, starRingEnd_apply, Complex.star_def,
      show -(↑(‖α‖ ^ 2) / 2) - g * conj α = -((‖α‖ ^ 2 : ℝ) : ℂ) / 2 - conj α * g by ring,
      h1, one_smul]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  rw [smul_smul]; congr 1
  rw [← mul_div_assoc, ← mul_assoc, h1, one_mul]

theorem weylOp_expVec_eq_antiNormalOrdered_tsum (α g : ℂ) :
    HasSum
      (fun j : ℕ ↦
        (Complex.exp (((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * (-conj α) ^ j / (j ! : ℂ)) •
          (annihilIter j ⟨expVec (g + α), expVec_mem_smoothSubmodule (g + α)⟩ : SymFock ℂ))
      (weylOp α (expVec g)) := by
  have hexp : HasSum (fun j : ℕ ↦ ((-conj α * (g + α)) ^ j / (j ! : ℂ)) • expVec (g + α))
      (Complex.exp (-conj α * (g + α)) • expVec (g + α)) := by
    simpa [Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp (-conj α * (g + α))).smul_const (expVec (g + α))
  have hs := hexp.const_smul (Complex.exp (((‖α‖ ^ 2 : ℝ) : ℂ) / 2))
  have hrhs : Complex.exp (((‖α‖ ^ 2 : ℝ) : ℂ) / 2) •
      (Complex.exp (-conj α * (g + α)) • expVec (g + α)) = weylOp α (expVec g) := by
    rw [smul_smul, ← Complex.exp_add, weylOp_expVec, RCLike.inner_apply, starRingEnd_apply,
      Complex.star_def, ofReal_norm_sq_eq_mul_conj]
    congr 2; ring
  rw [hrhs] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [annihilIter_expVec, smul_smul, smul_smul, mul_pow]; congr 1; ring

theorem stretchedDisplacement_expVec_eq_antiNormalOrdered_tsum (σ : ℝ) (ζ g : ℂ) :
    HasSum
      (fun j : ℕ ↦
        (Complex.exp (((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) * (-conj (ζ ^ (σ : ℂ))) ^ j / (j ! : ℂ)) •
          (annihilIter j ⟨expVec (g + ζ ^ (σ : ℂ)),
            expVec_mem_smoothSubmodule (g + ζ ^ (σ : ℂ))⟩ : SymFock ℂ))
      (stretchedDisplacement σ ζ (expVec g)) := by
  simpa only [stretchedDisplacement_def, norm_sq_cpow_ofReal] using
    weylOp_expVec_eq_antiNormalOrdered_tsum (ζ ^ (σ : ℂ)) g

/-- The convergent Fock series `exp(α a†) |n⟩ = ∑' k, (α^k / k!) • (a†)^k |n⟩`. -/
def createSeries (α : ℂ) (n : ℕ) : SymFock ℂ :=
  ∑' k : ℕ, (α ^ k / (k ! : ℂ)) •
    (createIter k ⟨numberState n, numberState_mem_smoothSubmodule n⟩ : SymFock ℂ)

/-- Unfolding lemma for `createSeries`. -/
theorem createSeries_def (α : ℂ) (n : ℕ) :
    createSeries α n = ∑' k : ℕ, (α ^ k / (k ! : ℂ)) •
      (createIter k ⟨numberState n, numberState_mem_smoothSubmodule n⟩ : SymFock ℂ) := by rfl

theorem summable_createSeries (α : ℂ) (n : ℕ) :
    Summable (fun k : ℕ ↦ (α ^ k / (k ! : ℂ)) •
      (createIter k ⟨numberState n, numberState_mem_smoothSubmodule n⟩ : SymFock ℂ)) := by
  refine (summable_const_mul_pow_div_sqrt_factorial (Real.sqrt ((2 : ℝ) ^ n)) ‖α‖
    (norm_nonneg α) fun k ↦ ?_).of_norm
  rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (norm_createIter_numberState_le k n) (by positivity)).trans_eq
    (by ring)

theorem hasSum_createSeries (α : ℂ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (α ^ k / (k ! : ℂ)) •
        (createIter k ⟨numberState n, numberState_mem_smoothSubmodule n⟩ : SymFock ℂ))
      (createSeries α n) :=
  (summable_createSeries α n).hasSum

theorem inner_numberState_createSeries (α : ℂ) (m n : ℕ) :
    ⟪numberState m, createSeries α n⟫_ℂ =
      if n ≤ m then
        (α ^ (m - n) / ((m - n)! : ℂ)) * ((Real.sqrt ((m ! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ)
      else 0 := by
  have hL := (hasSum_createSeries α n).mapL (innerSL ℂ (numberState m))
  change HasSum (fun k : ℕ ↦ ⟪numberState m, _⟫_ℂ) ⟪numberState m, createSeries α n⟫_ℂ at hL
  rw [← hL.tsum_eq]
  by_cases hnm : n ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hnm).elim, tsum_eq_single (m - n) fun k hk ↦ ?_]
    · rw [inner_smul_right, createIter_numberState, inner_smul_right, inner_numberState,
        Nat.add_sub_cancel' hnm]; simp
    · rw [inner_smul_right, createIter_numberState, inner_smul_right, inner_numberState,
        ite_eq_right_iff.mpr fun h ↦ (hk (by omega)).elim, mul_zero, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hnm h).elim]
    have hz : ∀ k : ℕ, ⟪numberState m, (α ^ k / (k ! : ℂ)) •
        (createIter k ⟨numberState n, numberState_mem_smoothSubmodule n⟩ : SymFock ℂ)⟫_ℂ = 0 :=
      fun k ↦ by
        rw [inner_smul_right, createIter_numberState, inner_smul_right, inner_numberState,
          ite_eq_right_iff.mpr fun h ↦ (hnm (by omega)).elim, mul_zero, mul_zero]
    simp_rw [hz]; exact tsum_zero

private def sectorEvalCLM (m : ℕ) : SymFock ℂ →L[ℂ] SymSector ℂ m :=
  LinearMap.mkContinuous
    { toFun := fun Ψ ↦ Ψ m, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun Ψ ↦ by dsimp; rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) Ψ m)

private lemma sectorEvalCLM_apply (m : ℕ) (Ψ : SymFock ℂ) : sectorEvalCLM m Ψ = Ψ m := rfl

theorem createSeries_mem_smoothSubmodule (α : ℂ) (n : ℕ) :
    createSeries α n ∈ smoothSubmodule := by
  rw [mem_smoothSubmodule_iff_summable]
  intro r
  rw [← summable_nat_add_iff n]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((Real.summable_pow_div_factorial (2 ^ (2 * r + 1) * ‖α‖ ^ 2)).mul_left
      ((2 : ℝ) ^ (n * (2 * r + 1))))
  have hts : (createSeries α n) (k + n) = ∑' b : ℕ, (sectorEvalCLM (k + n))
      ((α ^ b / (b ! : ℂ)) •
        (createIter b ⟨numberState n, numberState_mem_smoothSubmodule n⟩ : SymFock ℂ)) :=
    ((hasSum_createSeries α n).mapL (sectorEvalCLM (k + n))).tsum_eq.symm
  have hval : (createSeries α n) (k + n) = (α ^ k / (k ! : ℂ)) •
      ((Real.sqrt (((n + k)! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ) • symPow (k + n) (1 : ℂ) := by
    rw [hts, tsum_eq_single k]
    · rw [sectorEvalCLM_apply, lp.coeFn_smul, Pi.smul_apply, createIter_numberState,
        lp.coeFn_smul, Pi.smul_apply, numberState_def, Nat.add_comm n k, fockNumberVec_apply_same]
    · intro j hj
      rw [sectorEvalCLM_apply, lp.coeFn_smul, Pi.smul_apply, createIter_numberState,
        lp.coeFn_smul, Pi.smul_apply, numberState_def,
        fockNumberVec_apply_of_ne (by omega : k + n ≠ n + j), smul_zero, smul_zero]
  have hnorm : ‖(createSeries α n) (k + n)‖ ^ 2 =
      ((n + k).choose k : ℝ) * (‖α‖ ^ 2) ^ k / (k ! : ℝ) := by
    rw [hval, norm_smul, norm_smul, norm_symPow, norm_one, one_pow, mul_one, norm_div, norm_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul,
      factorial_add_eq_choose n k]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  rw [hnorm]
  have h1 : ((k + n : ℕ) : ℝ) ^ (2 * r) ≤ ((2 : ℝ) ^ (n + k)) ^ (2 * r) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by rw [Nat.add_comm k n]; exact_mod_cast (Nat.lt_two_pow_self (n := n + k)).le) _
  have h2 : ((n + k).choose k : ℝ) ≤ (2 : ℝ) ^ (n + k) :=
    by exact_mod_cast Nat.choose_le_two_pow (n + k) k
  have hpow : ((2 : ℝ) ^ (n + k)) ^ (2 * r) * (2 : ℝ) ^ (n + k) =
      (2 : ℝ) ^ (n * (2 * r + 1)) * ((2 : ℝ) ^ (2 * r + 1)) ^ k := by
    rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; congr 1; ring
  calc ((k + n : ℕ) : ℝ) ^ (2 * r) * (((n + k).choose k : ℝ) * (‖α‖ ^ 2) ^ k / (k ! : ℝ))
      ≤ ((2 : ℝ) ^ (n + k)) ^ (2 * r) * ((2 : ℝ) ^ (n + k) * (‖α‖ ^ 2) ^ k / (k ! : ℝ)) := by
        gcongr
    _ = (2 : ℝ) ^ (n * (2 * r + 1)) * ((2 ^ (2 * r + 1) * ‖α‖ ^ 2) ^ k / (k ! : ℝ)) := by
        rw [← mul_div_assoc, ← mul_assoc, hpow, mul_pow]; ring

theorem createSeries_mem_fockWeightDomain_pow (α : ℂ) (n j : ℕ) :
    createSeries α n ∈ fockWeightDomain (fun m : ℕ ↦ (m : ℂ) ^ j) :=
  (mem_smoothSubmodule_iff _).mp (createSeries_mem_smoothSubmodule α n) j

private lemma norm_annihilIter_createSeries_le (α : ℂ) (n j : ℕ) :
    ‖(annihilIter j ⟨createSeries α n, createSeries_mem_smoothSubmodule α n⟩ : SymFock ℂ)‖ ≤
      (2 : ℝ) ^ n * Real.exp (2 * ‖α‖ ^ 2) * Real.sqrt (j ! : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← tsum_norm_sq_inner_fockNumberVec,
    ← Real.sqrt_sq (mul_nonneg (by positivity) (Real.exp_pos _).le),
    ← Real.sqrt_mul (sq_nonneg _)]
  simp_rw [← numberState_def]
  refine Real.sqrt_le_sqrt ?_
  let f : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (2 * n) * (j ! : ℝ) * ((4 * ‖α‖ ^ 2) ^ k / (k ! : ℝ))
  let g : ℕ → ℝ := fun m ↦ ‖⟪numberState m, (annihilIter j ⟨createSeries α n,
    createSeries_mem_smoothSubmodule α n⟩ : SymFock ℂ)⟫_ℂ‖ ^ 2
  have hf_sum : Summable f := (Real.summable_pow_div_factorial (4 * ‖α‖ ^ 2)).mul_left _
  have hf_tsum : ∑' k : ℕ, f k = ((2 : ℝ) ^ n * Real.exp (2 * ‖α‖ ^ 2)) ^ 2 * (j ! : ℝ) := by
    dsimp only [f]
    rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (4 * ‖α‖ ^ 2)).tsum_eq,
      Real.exp_eq_exp_ℝ, ← Real.exp_eq_exp_ℝ, mul_pow, ← Real.exp_nat_mul, ← pow_mul,
      show ((2 : ℕ) : ℝ) * (2 * ‖α‖ ^ 2) = 4 * ‖α‖ ^ 2 by norm_num; ring]; ring
  have hterm : ∀ m : ℕ, n ≤ m + j → g m ≤ f (m + j - n) := fun m hnmj ↦ by
    dsimp only [g]
    rw [inner_numberState_annihilIter, inner_numberState_createSeries,
      ite_eq_left_iff.mpr fun h ↦ (h hnmj).elim, norm_mul, norm_mul, norm_div, norm_pow,
      Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      ← pow_mul, mul_comm (m + j - n) 2, pow_mul]
    set k := m + j - n
    have hmj : m + j = n + k := by omega
    have h1 : (((m + j)! : ℝ) / (m ! : ℝ)) = ((m + j).choose j : ℝ) * (j ! : ℝ) := by
      rw [factorial_add_eq_choose m j,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    have h2 : (((m + j)! : ℝ) / (n ! : ℝ)) = ((n + k).choose k : ℝ) * (k ! : ℝ) := by
      rw [hmj, factorial_add_eq_choose n k,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    have hc1 : ((m + j).choose j : ℝ) ≤ (2 : ℝ) ^ (n + k) := by
      rw [hmj]; exact_mod_cast Nat.choose_le_two_pow (n + k) j
    have hc2 : ((n + k).choose k : ℝ) ≤ (2 : ℝ) ^ (n + k) :=
      by exact_mod_cast Nat.choose_le_two_pow (n + k) k
    rw [h1, h2]
    calc ((m + j).choose j : ℝ) * (j ! : ℝ) *
          ((‖α‖ ^ 2) ^ k / (k ! : ℝ) ^ 2 * (((n + k).choose k : ℝ) * (k ! : ℝ)))
        = ((m + j).choose j : ℝ) * ((n + k).choose k : ℝ) * (j ! : ℝ) *
            ((‖α‖ ^ 2) ^ k / (k ! : ℝ)) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      _ ≤ (2 : ℝ) ^ (n + k) * (2 : ℝ) ^ (n + k) * (j ! : ℝ) * ((‖α‖ ^ 2) ^ k / (k ! : ℝ)) := by
          gcongr
      _ = f k := by
          dsimp only [f]; rw [pow_add, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  change (∑' m : ℕ, g m) ≤ _
  rw [← hf_tsum]
  by_cases hjn : j ≤ n
  · have hzero : ∀ m < n - j, g m = 0 := fun m hm ↦ by
      dsimp only [g]; rw [inner_numberState_annihilIter, inner_numberState_createSeries,
        ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, norm_zero, sq, mul_zero]
    have hshift_le : ∀ m : ℕ, g (m + (n - j)) ≤ f m := fun m ↦ by
      have h := hterm (m + (n - j)) (by omega)
      rwa [show m + (n - j) + j - n = m by omega] at h
    have hs_m : Summable (fun m : ℕ ↦ g (m + (n - j))) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hshift_le hf_sum
    rw [tsum_shift_eq_of_zero (n - j) hzero hs_m]
    exact hs_m.tsum_le_tsum hshift_le hf_sum
  · have hle_all : ∀ m : ℕ, g m ≤ f (m + (j - n)) := fun m ↦ by
      have h := hterm m (by omega)
      rwa [show m + j - n = m + (j - n) by omega] at h
    have hf_shift : Summable (fun m : ℕ ↦ f (m + (j - n))) :=
      (summable_nat_add_iff (j - n)).mpr hf_sum
    have hs_all : Summable g := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_all hf_shift
    have hf_le : (∑' m : ℕ, f (m + (j - n))) ≤ ∑' k : ℕ, f k := by
      have h := hf_sum.hasSum; rw [← hasSum_nat_add_iff' (j - n)] at h; rw [h.tsum_eq]
      exact sub_le_self _ (Finset.sum_nonneg fun k _ ↦ by dsimp only [f]; positivity)
    exact (hs_all.tsum_le_tsum hle_all hf_shift).trans hf_le

private lemma hasSum_choose_mul_pow_div_factorial (x : ℂ) (r : ℕ) :
    HasSum (fun s : ℕ ↦ (s.choose r : ℂ) * x ^ s / (s ! : ℂ))
      (x ^ r / (r ! : ℂ) * Complex.exp x) := by
  rw [← hasSum_nat_add_iff' r]
  have hzero : (∑ s ∈ Finset.range r, (s.choose r : ℂ) * x ^ s / (s ! : ℂ)) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs)]
  rw [hzero, sub_zero]
  have hexp : HasSum (fun s : ℕ ↦ x ^ s / (s ! : ℂ)) (Complex.exp x) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp x
  refine (hexp.mul_left (x ^ r / (r ! : ℂ))).congr_fun fun s ↦ ?_
  have hch : ((s + r)! : ℂ) = ((s + r).choose r : ℂ) * (r ! : ℂ) * (s ! : ℂ) := by
    exact_mod_cast factorial_add_eq_choose s r
  rw [hch, pow_add]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s),
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left r s)).ne']

private lemma hasSum_add_choose_mul_neg_pow_div_factorial (a b : ℕ) (x : ℂ) :
    HasSum (fun s : ℕ ↦ ((a + s).choose b : ℂ) * (-x) ^ s / (s ! : ℂ))
      (Complex.exp (-x) * (Polynomial.genLaguerre ℂ ((a : ℂ) - b) b).eval x) := by
  have hsum := hasSum_sum (s := Finset.range (b + 1)) fun i _ ↦
    (hasSum_choose_mul_pow_div_factorial (-x) (b - i)).mul_left (a.choose i : ℂ)
  have hcon : ∀ s : ℕ, ((a + s).choose b : ℂ) * (-x) ^ s / (s ! : ℂ) =
      ∑ i ∈ Finset.range (b + 1),
        (a.choose i : ℂ) * ((s.choose (b - i) : ℂ) * (-x) ^ s / (s ! : ℂ)) := fun s ↦ by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        a.choose i * s.choose j) b, Nat.succ_eq_add_one, Nat.cast_sum, Finset.sum_mul,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hlag : (∑ i ∈ Finset.range (b + 1),
      (a.choose i : ℂ) * ((-x) ^ (b - i) / ((b - i)! : ℂ) * Complex.exp (-x))) =
      Complex.exp (-x) * (Polynomial.genLaguerre ℂ ((a : ℂ) - b) b).eval x := by
    have href := (Finset.sum_range_reflect (fun i ↦
      (a.choose i : ℂ) * ((-x) ^ (b - i) / ((b - i)! : ℂ) * Complex.exp (-x))) (b + 1)).symm
    simp only [Nat.add_sub_cancel] at href
    rw [href, Polynomial.genLaguerre_def, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.sub_sub_self hkb, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, sub_add_cancel, Ring.choose_natCast]
    rw [show (-x) ^ k = (-1 : ℂ) ^ k * x ^ k by rw [neg_eq_neg_one_mul, mul_pow]]; ring
  rw [hlag] at hsum; exact hsum.congr_fun hcon

private lemma sqrt_factorial_ratio_anti {a b s d : ℕ} (had : a + s = b + d) :
    ((Real.sqrt (((a + s)! : ℝ) / (a ! : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (((a + s)! : ℝ) / (b ! : ℝ)) : ℝ) : ℂ) / ((d ! : ℂ) * (s ! : ℂ)) =
      ((Real.sqrt ((b ! : ℝ) / (a ! : ℝ)) : ℝ) : ℂ) * (((a + s).choose b : ℂ) / (s ! : ℂ)) := by
  have hrt : Real.sqrt (((a + s)! : ℝ) / (a ! : ℝ)) * Real.sqrt (((a + s)! : ℝ) / (b ! : ℝ)) =
      Real.sqrt ((b ! : ℝ) / (a ! : ℝ)) * (((a + s)! : ℝ) / (b ! : ℝ)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)]
  have hch : ((a + s)! : ℂ) = ((a + s).choose b : ℂ) * (b ! : ℂ) * (d ! : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : b ≤ a + s)
    rw [show a + s - b = d by omega] at h; exact_mod_cast h.symm
  rw [← Complex.ofReal_mul, hrt, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, hch]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)]

theorem weylOp_numberState_eq_antiNormalOrdered_tsum (α : ℂ) (n : ℕ) :
    HasSum
      (fun j : ℕ ↦
        (Complex.exp (((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * (-conj α) ^ j / (j ! : ℂ)) •
          (annihilIter j ⟨createSeries α n, createSeries_mem_smoothSubmodule α n⟩ : SymFock ℂ))
      (weylOp α (numberState n)) := by
  let E : ℂ := Complex.exp (((‖α‖ ^ 2 : ℝ) : ℂ) / 2)
  let v : ℕ → SymFock ℂ := fun j ↦ (E * (-conj α) ^ j / (j ! : ℂ)) •
    (annihilIter j ⟨createSeries α n, createSeries_mem_smoothSubmodule α n⟩ : SymFock ℂ)
  have hv_sum : Summable (fun j : ℕ ↦ ‖v j‖) := by
    refine summable_const_mul_pow_div_sqrt_factorial
      (‖E‖ * ((2 : ℝ) ^ n * Real.exp (2 * ‖α‖ ^ 2))) ‖α‖ (norm_nonneg α) fun j ↦ ?_
    dsimp only [v]
    rw [norm_smul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_conj,
      Complex.norm_natCast]
    have h12 : Real.sqrt (j ! : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ j * (j ! : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
    exact (mul_le_mul_of_nonneg_left ((norm_annihilIter_createSeries_le α n j).trans
      (mul_le_mul_of_nonneg_left h12 (by positivity))) (by positivity)).trans_eq (by ring)
  have hsum_v : HasSum v (∑' j : ℕ, v j) := hv_sum.of_norm.hasSum
  have heq : (∑' j : ℕ, v j) = weylOp α (numberState n) := by
    refine eq_of_inner_fockNumberVec fun m ↦ ?_
    rw [← numberState_def]
    have hL := hsum_v.mapL (innerSL ℂ (numberState m))
    change HasSum (fun j : ℕ ↦ ⟪numberState m, v j⟫_ℂ) ⟪numberState m, ∑' j : ℕ, v j⟫_ℂ at hL
    have hce : E * Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ)) =
        Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) := by
      dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring
    have hR : HasSum (fun j : ℕ ↦ ⟪numberState m, v j⟫_ℂ)
        ⟪numberState m, weylOp α (numberState n)⟫_ℂ := by
      by_cases hnm : n ≤ m
      · rw [inner_numberState_weylOp_numberState α hnm]
        have hs := (hasSum_add_choose_mul_neg_pow_div_factorial m n ((‖α‖ ^ 2 : ℝ) : ℂ)).mul_left
          (((Real.sqrt ((n ! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) * α ^ (m - n) * E)
        rw [mul_assoc (_ * _) E, ← mul_assoc E, hce, ← mul_assoc] at hs
        refine hs.congr_fun fun j ↦ ?_
        dsimp only [v]
        rw [inner_smul_right, inner_numberState_annihilIter, inner_numberState_createSeries,
          ite_eq_left_iff.mpr fun h ↦ (h (by omega : n ≤ m + j)).elim]
        have hpow : (-conj α) ^ j * α ^ (m + j - n) =
            α ^ (m - n) * (-((‖α‖ ^ 2 : ℝ) : ℂ)) ^ j := by
          rw [show m + j - n = (m - n) + j by omega, pow_add, ofReal_norm_sq_eq_mul_conj,
            neg_eq_neg_one_mul (α * conj α), neg_eq_neg_one_mul (conj α), mul_pow, mul_pow,
            mul_pow]; ring
        have hrat := sqrt_factorial_ratio_anti (a := m) (b := n) (s := j) (d := m + j - n)
          (by omega)
        have hre : E * (-conj α) ^ j / (j ! : ℂ) * (((Real.sqrt (((m + j)! : ℝ) / (m ! : ℝ)) :
            ℝ) : ℂ) * (α ^ (m + j - n) / ((m + j - n)! : ℂ) *
            ((Real.sqrt (((m + j)! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ))) =
            E * ((-conj α) ^ j * α ^ (m + j - n)) * (((Real.sqrt (((m + j)! : ℝ) / (m ! : ℝ)) :
              ℝ) : ℂ) * ((Real.sqrt (((m + j)! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ) /
              (((m + j - n)! : ℂ) * (j ! : ℂ))) := by ring
        rw [hre, hpow, hrat]; ring
      · have hmn : m ≤ n := by omega
        rw [inner_numberState_weylOp_numberState_of_le α hmn, ← hasSum_nat_add_iff' (n - m)]
        have hzero : (∑ j ∈ Finset.range (n - m), ⟪numberState m, v j⟫_ℂ) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjm := Finset.mem_range.mp hj
            dsimp only [v]
            rw [inner_smul_right, inner_numberState_annihilIter, inner_numberState_createSeries,
              ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, mul_zero]
        rw [hzero, sub_zero]
        have hs := (hasSum_add_choose_mul_neg_pow_div_factorial n m ((‖α‖ ^ 2 : ℝ) : ℂ)).mul_left
          (((Real.sqrt ((m ! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ) * (-conj α) ^ (n - m) * E)
        rw [mul_assoc (_ * _) E, ← mul_assoc E, hce, ← mul_assoc] at hs
        refine hs.congr_fun fun s ↦ ?_
        dsimp only [v]
        rw [inner_smul_right, inner_numberState_annihilIter, inner_numberState_createSeries,
          ite_eq_left_iff.mpr fun h ↦ (h (by omega : n ≤ m + (s + (n - m)))).elim,
          show m + (s + (n - m)) = n + s by omega, show n + s - n = s by omega]
        have hpow : (-conj α) ^ (s + (n - m)) * α ^ s =
            (-conj α) ^ (n - m) * (-((‖α‖ ^ 2 : ℝ) : ℂ)) ^ s := by
          rw [pow_add, ofReal_norm_sq_eq_mul_conj, neg_eq_neg_one_mul (α * conj α),
            neg_eq_neg_one_mul (conj α), mul_pow, mul_pow, mul_pow]; ring
        have hrat := sqrt_factorial_ratio_anti (a := n) (b := m) (s := s) (d := s + (n - m))
          (by omega)
        have hre : E * (-conj α) ^ (s + (n - m)) / ((s + (n - m))! : ℂ) *
            (((Real.sqrt (((n + s)! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) *
              (α ^ s / (s ! : ℂ) * ((Real.sqrt (((n + s)! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ))) =
            E * ((-conj α) ^ (s + (n - m)) * α ^ s) *
              (((Real.sqrt (((n + s)! : ℝ) / (n ! : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (((n + s)! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) /
                (((s + (n - m))! : ℂ) * (s ! : ℂ))) := by ring
        rw [hre, hpow, hrat]; ring
    exact hL.unique hR
  rwa [heq] at hsum_v

theorem stretchedDisplacement_numberState_eq_antiNormalOrdered_tsum (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    HasSum
      (fun j : ℕ ↦
        (Complex.exp (((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) * (-conj (ζ ^ (σ : ℂ))) ^ j / (j ! : ℂ)) •
          (annihilIter j ⟨createSeries (ζ ^ (σ : ℂ)) n,
            createSeries_mem_smoothSubmodule (ζ ^ (σ : ℂ)) n⟩ : SymFock ℂ))
      (stretchedDisplacement σ ζ (numberState n)) := by
  simpa only [stretchedDisplacement_def, norm_sq_cpow_ofReal] using
    weylOp_numberState_eq_antiNormalOrdered_tsum (ζ ^ (σ : ℂ)) n

end Papers.arxiv_2302_07563

