module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Laskin, "Stretched Coherent States",
   arXiv:2302.07563 (v1), https://arxiv.org/abs/2302.07563v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07563.StretchedSqueezing

import Mathlib.Analysis.PSeries

/-!
# Stretched Squeezed Displaced and Modified Number States (`arXiv:2302.07563v1`, §5.1)

Formalizes Section 5.1 (`eq.10.1`–`eq10.10`) of Nick Laskin, *Stretched Coherent States*
(`arXiv:2302.07563v1`), under standard Lean axioms:
* `stretchedSqueezedStretchedDisplacedNumberState`, `stretchedSqueezedNumberState` (`eq.10.1`,
  `eq10.2`, `eq10.3a`): norm=1, `n = 0`, `ζ = 0`, `ξ = 0` specializations, and `photonNumber.domain`
  membership.
* `hasSum_stretchedDisplacedNumberState` (`eq10.3`): Fock expansion of `|ζ, n⟩_σ` in terms of
  associated Laguerre polynomials `L_n^{(m-n)}(|ζ|^{2σ})`.
* `shiftedCreateSmooth`, `stretchedDisplacement_createIter_eq`,
  `stretchedDisplacement_createIter_vacuum_eq`,
  `stretchedDisplacedNumberState_eq_shiftedCreateSmooth` (`eq10.4`–`eq10.6`): invariance of
  `smoothSubmodule` under `stretchedDisplacement` and the shifted-creation representation
* `modifiedStretchedDisplacement_apply`,
  `modifiedStretchedDisplacement_eq_phase_smul_stretchedDisplacement`,
  `hasDerivAt_modifiedStretchedDisplacement_line`, `modifiedStretchedCoherentState_eq_phase_smul`
  (`eq10.7`–`eq10.9`): generator and exact BCH phase relation for `D_σ(α, ζ)` and `|α, ζ⟩_σ`.
* `hasSum_modifiedStretchedCoherentState_displacedNumber` (`eq10.10`): displaced-number expansion.
* `hasSum_modifiedStretchedCoherentState_numberState_prod`,
  `hasSum_modifiedStretchedCoherentState_numberState_iterated`,
  `tsum_modifiedStretchedCoherentState_numberState_iterated` (repaired L822–828): unconditional
  product and iterated Fock-state double series with the corrected `1 / √(m!)` coefficient.

## Main declarations

* `Papers.arxiv_2302_07563.stretchedSqueezedStretchedDisplacedNumberState`,
  `Papers.arxiv_2302_07563.stretchedSqueezedNumberState`
* `Papers.arxiv_2302_07563.hasSum_stretchedDisplacedNumberState`
* `Papers.arxiv_2302_07563.shiftedCreateSmooth`,
  `Papers.arxiv_2302_07563.stretchedDisplacedNumberState_eq_shiftedCreateSmooth`
* `Papers.arxiv_2302_07563.hasDerivAt_modifiedStretchedDisplacement_line`,
  `Papers.arxiv_2302_07563.modifiedStretchedDisplacement_eq_phase_smul_stretchedDisplacement`,
  `Papers.arxiv_2302_07563.modifiedStretchedCoherentState_eq_phase_smul`
* `Papers.arxiv_2302_07563.hasSum_modifiedStretchedCoherentState_displacedNumber`,
  `Papers.arxiv_2302_07563.hasSum_modifiedStretchedCoherentState_numberState_prod`,
  `Papers.arxiv_2302_07563.tsum_modifiedStretchedCoherentState_numberState_iterated`

## Source correspondence

* Section 5.1 (`eq.10.1`–`eq10.10`) of `N_Laskin_Stretched_Coherent_States_20230215.tex`
  (`arXiv:2302.07563v1`).

## Formalization Notes

* The double-series expansion after `eq10.10` (L822–828) writes `1 / √m` instead of `1 / √(m!)`.
  Here `hasSum_modifiedStretchedCoherentState_numberState_prod` and its iterated forms prove the
  repaired `1 / √(m!)` series.
-/

public section

noncomputable section

open Complex Filter PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace Nat Topology

namespace Papers.arxiv_2302_07563

/-! ### 1. Displaced and Squeezed Number States (`eq.10.1`–`eq10.3`) -/

/-- Stretched squeezed stretched displaced number state `|ζ, ξ, n⟩_{σ,υ} = D_σ(ζ) S_υ(ξ) |n⟩`
(`eq.10.1`). -/
def stretchedSqueezedStretchedDisplacedNumberState (σ υ : ℝ) (ζ ξ : ℂ) (n : ℕ) : SymFock ℂ :=
  stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ (numberState n))

/-- Unfolding lemma for `stretchedSqueezedStretchedDisplacedNumberState`. -/
theorem stretchedSqueezedStretchedDisplacedNumberState_def
    (σ υ : ℝ) (ζ ξ : ℂ) (n : ℕ) :
    stretchedSqueezedStretchedDisplacedNumberState σ υ ζ ξ n =
      stretchedDisplacement σ ζ (stretchedSqueezeOp υ ξ (numberState n)) := by
  rfl

/-- Stretched squeezed number state `|ξ, n⟩_υ = S_υ(ξ) |n⟩` (`eq10.2`). -/
def stretchedSqueezedNumberState (υ : ℝ) (ξ : ℂ) (n : ℕ) : SymFock ℂ :=
  stretchedSqueezeOp υ ξ (numberState n)

/-- Unfolding lemma for `stretchedSqueezedNumberState`. -/
theorem stretchedSqueezedNumberState_def (υ : ℝ) (ξ : ℂ) (n : ℕ) :
    stretchedSqueezedNumberState υ ξ n = stretchedSqueezeOp υ ξ (numberState n) := by
  rfl

@[simp]
theorem norm_stretchedSqueezedStretchedDisplacedNumberState
    (σ υ : ℝ) (ζ ξ : ℂ) (n : ℕ) :
    ‖stretchedSqueezedStretchedDisplacedNumberState σ υ ζ ξ n‖ = 1 := by
  rw [stretchedSqueezedStretchedDisplacedNumberState_def, norm_stretchedDisplacement,
    (stretchedSqueezeOp υ ξ).norm_map, norm_numberState]

@[simp]
theorem stretchedSqueezedStretchedDisplacedNumberState_zero_photon
    (σ υ : ℝ) (ζ ξ : ℂ) :
    stretchedSqueezedStretchedDisplacedNumberState σ υ ζ ξ 0 =
      stretchedSqueezedStretchedCoherentState σ υ ζ ξ := by
  rw [stretchedSqueezedStretchedDisplacedNumberState_def, numberState_zero,
    stretchedSqueezedStretchedCoherentState_def]

@[simp]
theorem stretchedSqueezedStretchedDisplacedNumberState_zero_left
    {σ : ℝ} (hσ : 0 < σ) (υ : ℝ) (ξ : ℂ) (n : ℕ) :
    stretchedSqueezedStretchedDisplacedNumberState σ υ 0 ξ n =
      stretchedSqueezedNumberState υ ξ n := by
  rw [stretchedSqueezedStretchedDisplacedNumberState_def, stretchedDisplacement_zero hσ]
  rfl

@[simp]
theorem stretchedSqueezedStretchedDisplacedNumberState_zero_right
    (σ : ℝ) {υ : ℝ} (hυ : 0 < υ) (ζ : ℂ) (n : ℕ) :
    stretchedSqueezedStretchedDisplacedNumberState σ υ ζ 0 n =
      stretchedDisplacedNumberState σ ζ n := by
  rw [stretchedSqueezedStretchedDisplacedNumberState_def, stretchedSqueezeOp_zero hυ,
    LinearIsometryEquiv.coe_refl, id_eq, stretchedDisplacedNumberState_def]

@[simp]
theorem stretchedDisplacedNumberState_zero_left
    {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    stretchedDisplacedNumberState σ 0 n = numberState n := by
  rw [stretchedDisplacedNumberState_def, stretchedDisplacement_zero hσ]
  rfl

theorem stretchedSqueezedStretchedDisplacedNumberState_mem_photonNumber_domain
    (σ υ : ℝ) (ζ ξ : ℂ) (n : ℕ) :
    stretchedSqueezedStretchedDisplacedNumberState σ υ ζ ξ n ∈ photonNumber.domain :=
  stretchedDisplacement_mem_photonNumber_domain σ ζ
    (stretchedSqueezeOp_mem_photonNumber_domain υ ξ (numberState_mem_photonNumber_domain n))

private theorem cpow_intCast_mul_eq (σ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) (k : ℤ) :
    (ζ ^ (σ : ℂ)) ^ k = ζ ^ ((σ : ℂ) * k) := by
  rw [Complex.cpow_def_of_ne_zero hζ, ← Complex.exp_int_mul, Complex.cpow_def_of_ne_zero hζ]
  congr 1; ring

/-- Fock expansion of the stretched displaced number state `|ζ, n⟩_σ` (`eq10.3`) for `ζ ≠ 0`. -/
theorem hasSum_stretchedDisplacedNumberState (σ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) (n : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          ((Real.sqrt ((n ! : ℝ) / (m ! : ℝ)) : ℝ) : ℂ) *
          ζ ^ ((σ : ℂ) * ((m : ℤ) - n)) *
          (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ)) •
          numberState m)
      (stretchedDisplacedNumberState σ ζ n) := by
  refine (hasSum_inner_numberState_smul (stretchedDisplacedNumberState σ ζ n)).congr_fun fun m ↦ ?_
  rw [stretchedDisplacedNumberState_def,
    inner_numberState_stretchedDisplacement_numberState_of_ne_zero σ hζ m n,
    cpow_intCast_mul_eq σ hζ]
  congr 1; push_cast; ring

/-! ### 2. Shifted Creation Operator Identity (`eq10.4`–`eq10.6`) -/

private theorem norm_sq_annihilOp_apply_sn {X : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (n : ℕ) :
    ‖annihilOp (1 : ℂ) ⟨X, hX⟩ n‖ ^ 2 = ((n + 1 : ℕ) : ℝ) * ‖X (n + 1)‖ ^ 2 := by
  have h1 : ⟪fockNumberVec n, annihilOp (1 : ℂ) ⟨X, hX⟩⟫_ℂ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ⟪fockNumberVec (n + 1), X⟫_ℂ := by
    have hadj := inner_annihilOp_eq_inner_createOp (1 : ℂ) ⟨X, hX⟩
      ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩
    dsimp only at hadj
    calc ⟪fockNumberVec n, annihilOp (1 : ℂ) ⟨X, hX⟩⟫_ℂ
        = conj ⟪annihilOp (1 : ℂ) ⟨X, hX⟩, fockNumberVec n⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj ⟪X, createOp (1 : ℂ) ⟨fockNumberVec n,
            fockNumberVec_mem_numberOpSqrt_domain n⟩⟫_ℂ :=
          congrArg (starRingEnd ℂ) hadj
      _ = ⟪createOp (1 : ℂ) ⟨fockNumberVec n, fockNumberVec_mem_numberOpSqrt_domain n⟩, X⟫_ℂ :=
          inner_conj_symm _ _
      _ = _ := by rw [createOp_fockNumberVec, inner_smul_left, Complex.conj_ofReal]
  rw [norm_apply_eq_norm_inner_numberState n _, norm_apply_eq_norm_inner_numberState (n + 1) X,
    numberState_def, numberState_def, h1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  push_cast; rfl

private theorem weylOp_mem_smoothSubmodule (f : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ smoothSubmodule) :
    weylOp f Ψ ∈ smoothSubmodule := by
  have hk : ∀ k : ℕ, ∀ Φ ∈ smoothSubmodule,
      Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ‖weylOp f Φ n‖ ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro Φ _
      simpa only [pow_zero, one_mul, ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (weylOp f Φ)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    | succ k ih =>
      intro Φ hΦ
      have hΦ' : Φ ∈ (numberOpSqrt (H := ℂ)).domain := smoothSubmodule_le_numberOpSqrt_domain hΦ
      have haΦ : annihilOp (1 : ℂ) ⟨Φ, hΦ'⟩ + f • Φ ∈ smoothSubmodule :=
        Submodule.add_mem _ (annihilOp_mem_smoothSubmodule hΦ) (Submodule.smul_mem _ _ hΦ)
      let hW_dom : weylOp f Φ ∈ (numberOpSqrt (H := ℂ)).domain :=
        weylOp_mem_numberOpSqrt_domain f hΦ'
      have hbog := congrArg (weylOp f) (weylOp_symm_annihilOp_weylOp f (1 : ℂ) ⟨Φ, hΦ'⟩)
      rw [LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply, map_one, mul_one] at hbog
      dsimp only at hbog
      have hs_ann : Summable
          (fun n : ℕ ↦ (n : ℝ) ^ k * ‖annihilOp (1 : ℂ) ⟨weylOp f Φ, hW_dom⟩ n‖ ^ 2) :=
        (ih _ haΦ).congr fun n ↦ congrArg (fun x : SymFock ℂ ↦ (n : ℝ) ^ k * ‖x n‖ ^ 2) hbog.symm
      have hs_base : Summable (fun m : ℕ ↦ ‖weylOp f Φ m‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (weylOp f Φ)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hs_0 : Summable (fun n : ℕ ↦ ‖weylOp f Φ (n + 1)‖ ^ 2) :=
        (summable_nat_add_iff 1).mpr hs_base
      refine (summable_nat_add_iff 1).mp ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((hs_ann.mul_left ((2 : ℝ) ^ k)).add hs_0)
      rw [norm_sq_annihilOp_apply_sn hW_dom n]
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (k + 1) ≤
          (2 : ℝ) ^ k * (n : ℝ) ^ k * (n + 1 : ℝ) + 1 := by
        rcases n with _ | m
        · simp
        · have hle : ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          have hk1 : ((m + 1 + 1 : ℕ) : ℝ) ^ k ≤
              (2 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle k
          calc ((m + 1 + 1 : ℕ) : ℝ) ^ (k + 1)
              = ((m + 1 + 1 : ℕ) : ℝ) ^ k * ((m + 1 + 1 : ℕ) : ℝ) := by
                  rw [pow_succ]
            _ ≤ (2 : ℝ) ^ k * ((m + 1 : ℕ) : ℝ) ^ k * ((m + 1 + 1 : ℕ) : ℝ) := by
                  exact mul_le_mul_of_nonneg_right hk1 (by positivity)
            _ ≤ _ := by push_cast; linarith
      calc ((n + 1 : ℕ) : ℝ) ^ (k + 1) * ‖weylOp f Φ (n + 1)‖ ^ 2
          ≤ ((2 : ℝ) ^ k * (n : ℝ) ^ k * (n + 1 : ℝ) + 1) * ‖weylOp f Φ (n + 1)‖ ^ 2 := by
              exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = (2 : ℝ) ^ k * ((n : ℝ) ^ k * (((n + 1 : ℕ) : ℝ) * ‖weylOp f Φ (n + 1)‖ ^ 2)) +
              ‖weylOp f Φ (n + 1)‖ ^ 2 := by push_cast; ring
  rw [mem_smoothSubmodule_iff_summable]
  intro r
  exact hk (2 * r) Ψ hΨ

/-- `stretchedDisplacement σ ζ` preserves `smoothSubmodule`. -/
theorem stretchedDisplacement_mem_smoothSubmodule (σ : ℝ) (ζ : ℂ) {Ψ : SymFock ℂ}
    (hΨ : Ψ ∈ smoothSubmodule) :
    stretchedDisplacement σ ζ Ψ ∈ smoothSubmodule := by
  rw [stretchedDisplacement_def]; exact weylOp_mem_smoothSubmodule (ζ ^ (σ : ℂ)) hΨ

/-- Every stretched coherent state belongs to `smoothSubmodule`. -/
theorem stretchedCoherentState_mem_smoothSubmodule (σ : ℝ) (ζ : ℂ) :
    stretchedCoherentState σ ζ ∈ smoothSubmodule := by
  rw [← stretchedDisplacement_vacuum]
  exact stretchedDisplacement_mem_smoothSubmodule σ ζ vacuumState_mem_smoothSubmodule

/-- Shifted creation operator `a† - c • 1` on `smoothSubmodule` (`eq10.5`, `eq10.6`). -/
def shiftedCreateSmooth (c : ℂ) : smoothSubmodule →ₗ[ℂ] smoothSubmodule :=
  createSmooth - c • LinearMap.id

/-- Unfolding lemma for `shiftedCreateSmooth`. -/
theorem shiftedCreateSmooth_def (c : ℂ) :
    shiftedCreateSmooth c = createSmooth - c • LinearMap.id := by
  rfl

@[simp]
theorem shiftedCreateSmooth_apply (c : ℂ) (Ψ : smoothSubmodule) :
    (shiftedCreateSmooth c Ψ : SymFock ℂ) =
      create ⟨Ψ, create_domain ▸ smoothSubmodule_le_numberOpSqrt_domain Ψ.2⟩ -
        c • (Ψ : SymFock ℂ) := by
  rw [shiftedCreateSmooth_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Submodule.coe_sub, Submodule.coe_smul, coe_createSmooth,
    create_apply_eq (create_domain ▸ smoothSubmodule_le_numberOpSqrt_domain Ψ.2)
      (smoothSubmodule_le_numberOpSqrt_domain Ψ.2)]

/-- Conjugation of `createIter n` by `D_σ(ζ)` yields `(a† - conj(ζ^σ))^n D_σ(ζ)`
(`eq10.4`, `eq10.5`). -/
theorem stretchedDisplacement_createIter_eq (σ : ℝ) (ζ : ℂ) (n : ℕ) (Ψ : smoothSubmodule) :
    stretchedDisplacement σ ζ (createIter n Ψ : SymFock ℂ) =
      (((shiftedCreateSmooth (conj (ζ ^ (σ : ℂ)))) ^ n)
        ⟨stretchedDisplacement σ ζ Ψ, stretchedDisplacement_mem_smoothSubmodule σ ζ Ψ.2⟩ :
        SymFock ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    let lhsDom : smoothSubmodule := ⟨stretchedDisplacement σ ζ (createIter k Ψ : SymFock ℂ),
      stretchedDisplacement_mem_smoothSubmodule σ ζ (createIter k Ψ).2⟩
    let rhsDom : smoothSubmodule :=
      ((shiftedCreateSmooth (conj (ζ ^ (σ : ℂ)))) ^ k)
        ⟨stretchedDisplacement σ ζ Ψ, stretchedDisplacement_mem_smoothSubmodule σ ζ Ψ.2⟩
    have hdom : lhsDom = rhsDom := Subtype.ext ih
    have hconj := congrArg (stretchedDisplacement σ ζ)
      (stretchedDisplacement_symm_create_stretchedDisplacement σ ζ
        (smoothSubmodule_le_numberOpSqrt_domain (createIter k Ψ).2))
    rw [stretchedDisplacement_unitary_right, map_add, map_smul] at hconj
    have hstep : stretchedDisplacement σ ζ
        (create ⟨(createIter k Ψ : SymFock ℂ),
          create_domain ▸ smoothSubmodule_le_numberOpSqrt_domain (createIter k Ψ).2⟩) =
        (shiftedCreateSmooth (conj (ζ ^ (σ : ℂ))) lhsDom : SymFock ℂ) := by
      rw [shiftedCreateSmooth_apply]
      change stretchedDisplacement σ ζ
          (create ⟨(createIter k Ψ : SymFock ℂ), _⟩) =
        create ⟨stretchedDisplacement σ ζ (createIter k Ψ : SymFock ℂ), _⟩ -
          conj (ζ ^ (σ : ℂ)) • stretchedDisplacement σ ζ (createIter k Ψ : SymFock ℂ)
      rw [hconj]; abel
    rw [createIter_succ, coe_createSmooth,
      ← create_apply_eq (create_domain ▸ smoothSubmodule_le_numberOpSqrt_domain (createIter k Ψ).2)
        (smoothSubmodule_le_numberOpSqrt_domain (createIter k Ψ).2),
      hstep, hdom, pow_succ', mul_apply_eq_comp]

/-- Vacuum-seeded form of `eq10.4`–`eq10.5`. -/
theorem stretchedDisplacement_createIter_vacuum_eq (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    stretchedDisplacement σ ζ
        (createIter n ⟨vacuumState, vacuumState_mem_smoothSubmodule⟩ : SymFock ℂ) =
      (((shiftedCreateSmooth (conj (ζ ^ (σ : ℂ)))) ^ n)
        ⟨stretchedCoherentState σ ζ, stretchedCoherentState_mem_smoothSubmodule σ ζ⟩ :
        SymFock ℂ) := by
  have hv :
      (⟨stretchedDisplacement σ ζ vacuumState,
          stretchedDisplacement_mem_smoothSubmodule σ ζ vacuumState_mem_smoothSubmodule⟩ :
        smoothSubmodule) =
      ⟨stretchedCoherentState σ ζ, stretchedCoherentState_mem_smoothSubmodule σ ζ⟩ :=
    Subtype.ext (stretchedDisplacement_vacuum σ ζ)
  rw [stretchedDisplacement_createIter_eq, hv]

/-- Shifted-creation representation `|ζ, n⟩_σ = (n!)^{-1/2} (a† - conj(ζ^σ))^n |ζ⟩_σ`
(`eq10.6`). -/
theorem stretchedDisplacedNumberState_eq_shiftedCreateSmooth (σ : ℝ) (ζ : ℂ) (n : ℕ) :
    stretchedDisplacedNumberState σ ζ n =
      (((Real.sqrt (n ! : ℝ))⁻¹ : ℝ) : ℂ) •
        (((shiftedCreateSmooth (conj (ζ ^ (σ : ℂ)))) ^ n)
          ⟨stretchedCoherentState σ ζ, stretchedCoherentState_mem_smoothSubmodule σ ζ⟩ :
          SymFock ℂ) := by
  have hiter : (createIter n ⟨vacuumState, vacuumState_mem_smoothSubmodule⟩ : SymFock ℂ) =
      (iterCreate n vacuumFinite : SymFock ℂ) := by
    induction n with
    | zero => simp [vacuumState_def]
    | succ k ih =>
      rw [createIter_succ, iterCreate_succ, coe_createSmooth,
        ← create_apply_eq (create_domain ▸ smoothSubmodule_le_numberOpSqrt_domain
          (createIter k ⟨vacuumState, vacuumState_mem_smoothSubmodule⟩).2)
          (smoothSubmodule_le_numberOpSqrt_domain
            (createIter k ⟨vacuumState, vacuumState_mem_smoothSubmodule⟩).2)]
      congr 1; exact Subtype.ext ih
  rw [stretchedDisplacedNumberState_def, numberState_eq_iterCreate_vacuum n, map_smul, ← hiter,
    stretchedDisplacement_createIter_vacuum_eq]

/-! ### 3. Modified Stretched Displacement Operator (`eq10.7`–`eq10.10`) -/

/-- Application formula `D_σ(α, ζ) Ψ = D_σ(ζ) (D_σ(α) (D_σ(ζ)⁺ Ψ))` (`eq10.7`). -/
theorem modifiedStretchedDisplacement_apply (σ : ℝ) (α ζ : ℂ) (Ψ : SymFock ℂ) :
    modifiedStretchedDisplacement σ α ζ Ψ =
      stretchedDisplacement σ ζ
        (stretchedDisplacement σ α ((stretchedDisplacement σ ζ).symm Ψ)) := by
  rw [modifiedStretchedDisplacement_def]; rfl

private theorem phase_conj_sub_conj_eq (u v : ℂ) :
    -Complex.I * ((⟪u, -v⟫_ℂ).im : ℂ) + -Complex.I * ((⟪v, u⟫_ℂ).im : ℂ) =
      conj u * v - u * conj v := by
  have h1 : (⟪u, -v⟫_ℂ).im = -(conj u * v).im := by
    simp [RCLike.inner_apply, Complex.neg_im, mul_comm]
  have h2 : (⟪v, u⟫_ℂ).im = -(conj u * v).im := by
    have hs : ⟪v, u⟫_ℂ = conj (conj u * v) := by
      simp [RCLike.inner_apply, mul_comm]
    rw [hs, Complex.conj_im]
  rw [h1, h2]
  have hdiff : conj u * v - u * conj v = 2 * Complex.I * (((conj u * v).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hdiff]; push_cast; ring

/-- Exact BCH operator identity `D_σ(α, ζ) = exp(α^{σ*} ζ^σ - α^σ ζ^{σ*}) D_σ(α)` (`eq10.9`). -/
theorem modifiedStretchedDisplacement_eq_phase_smul_stretchedDisplacement
    (σ : ℝ) (α ζ : ℂ) (Ψ : SymFock ℂ) :
    modifiedStretchedDisplacement σ α ζ Ψ =
      Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ))) •
        stretchedDisplacement σ α Ψ := by
  let u := α ^ (σ : ℂ)
  let v := ζ ^ (σ : ℂ)
  rw [modifiedStretchedDisplacement_apply, stretchedDisplacement_symm, stretchedDisplacement_def,
    stretchedDisplacement_def, weylOp_comp_apply, weylOp_comp_apply, smul_smul,
    ← Complex.exp_add]
  have hsum : v + u + -v = u := by ring
  have him : (⟪v + u, -v⟫_ℂ).im = (⟪u, -v⟫_ℂ).im := by
    rw [inner_add_left, Complex.add_im]
    have hv : (⟪v, -v⟫_ℂ).im = 0 := by simp [RCLike.inner_apply]; ring
    rw [hv, zero_add]
  rw [hsum, him, add_comm (-Complex.I * ((⟪v, u⟫_ℂ).im : ℂ)), phase_conj_sub_conj_eq u v]

/-- One-parameter differentiation of the modified stretched displacement group (`eq10.7`):
`(d/dt)|_{t=t₀} D_σ(ζ) W(t α^σ) D_σ(ζ)⁺ Ψ` has generator `α^σ (a† - ζ^{σ*}) - α^{σ*} (a - ζ^σ)`.
-/
theorem hasDerivAt_modifiedStretchedDisplacement_line
    (σ : ℝ) (α ζ : ℂ) {Ψ : SymFock ℂ} (hΨ : Ψ ∈ annihil.domain) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        stretchedDisplacement σ ζ
          (weylOp ((t : ℂ) • (α ^ (σ : ℂ))) ((stretchedDisplacement σ ζ).symm Ψ)))
      (stretchedDisplacement σ ζ
        (weylOp ((t₀ : ℂ) • (α ^ (σ : ℂ)))
          ((stretchedDisplacement σ ζ).symm
            ((α ^ (σ : ℂ)) • (create ⟨Ψ, create_domain ▸ (annihil_domain ▸ hΨ)⟩ -
                conj (ζ ^ (σ : ℂ)) • Ψ) -
              conj (α ^ (σ : ℂ)) • (annihil ⟨Ψ, hΨ⟩ - (ζ ^ (σ : ℂ)) • Ψ)))))
      t₀ := by
  have hΨ' : Ψ ∈ (numberOpSqrt (H := ℂ)).domain := annihil_domain ▸ hΨ
  have hsymm := stretchedDisplacement_symm_mem_numberOpSqrt_domain σ ζ hΨ'
  have hd := hasDerivAt_weylOp_line (α ^ (σ : ℂ)) ⟨(stretchedDisplacement σ ζ).symm Ψ, hsymm⟩ t₀
  let L := (stretchedDisplacement σ ζ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ hd
  have hc_conj := stretchedDisplacement_create_stretchedDisplacement_symm σ ζ hΨ'
  have ha_conj := stretchedDisplacement_annihil_stretchedDisplacement_symm σ ζ hΨ'
  have hgen :
      (stretchedDisplacement σ ζ).symm
          ((α ^ (σ : ℂ)) • (create ⟨Ψ, create_domain ▸ (annihil_domain ▸ hΨ)⟩ -
              conj (ζ ^ (σ : ℂ)) • Ψ) -
            conj (α ^ (σ : ℂ)) • (annihil ⟨Ψ, hΨ⟩ - (ζ ^ (σ : ℂ)) • Ψ)) =
        antiFieldOp (α ^ (σ : ℂ)) ⟨(stretchedDisplacement σ ζ).symm Ψ, hsymm⟩ := by
    have hanti := antiFieldOp_complex_apply (α ^ (σ : ℂ))
      ⟨(stretchedDisplacement σ ζ).symm Ψ, hsymm⟩
    dsimp only at hanti
    refine Eq.trans ?_ hanti.symm
    rw [← hc_conj, ← ha_conj, map_sub, map_smul, map_smul,
      stretchedDisplacement_unitary_left, stretchedDisplacement_unitary_left]
  refine hcomp.congr_deriv ?_
  change stretchedDisplacement σ ζ _ = stretchedDisplacement σ ζ _
  exact congrArg
    (fun x ↦ stretchedDisplacement σ ζ (weylOp ((t₀ : ℂ) • (α ^ (σ : ℂ))) x)) hgen.symm

/-- Exact BCH relation for modified stretched coherent states (`eq10.9`). -/
theorem modifiedStretchedCoherentState_eq_phase_smul (σ : ℝ) (α ζ : ℂ) :
    modifiedStretchedCoherentState σ α ζ =
      Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ))) •
        stretchedDisplacement σ α (stretchedCoherentState σ ζ) := by
  rw [modifiedStretchedCoherentState_def,
    modifiedStretchedDisplacement_eq_phase_smul_stretchedDisplacement]

/-- Displaced-number-state expansion of `|α, ζ⟩_σ` (`eq10.10`). -/
theorem hasSum_modifiedStretchedCoherentState_displacedNumber (σ : ℝ) (α ζ : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ))) *
          Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ))) •
          stretchedDisplacedNumberState σ α n)
      (modifiedStretchedCoherentState σ α ζ) := by
  let p := Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ)))
  let T : SymFock ℂ →L[ℂ] SymFock ℂ :=
    p • (stretchedDisplacement σ α).toLinearIsometry.toContinuousLinearMap
  have hs := (hasSum_stretchedCoherentState_numberState σ ζ).mapL T
  rw [show T (stretchedCoherentState σ ζ) = modifiedStretchedCoherentState σ α ζ from
    (modifiedStretchedCoherentState_eq_phase_smul σ α ζ).symm] at hs
  refine hs.congr_fun fun n ↦ ?_
  dsimp only [T, smul_apply]
  change _ = p • stretchedDisplacement σ α (_ • numberState n)
  rw [map_smul, smul_smul, stretchedDisplacedNumberState_def]
  congr 1; ring

/-! ### 4. Repaired Double-Series Expansion in Number States (L822–828) -/

private theorem summable_rpow_div_sqrt_factorial_sn {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun n : ℕ ↦ R ^ n / Real.sqrt (n ! : ℝ)) := by
  have ht : Tendsto (fun n : ℕ ↦ ((2 * R) ^ 2) ^ n / (n ! : ℝ)) cofinite (𝓝 0) :=
    (Real.summable_pow_div_factorial ((2 * R) ^ 2)).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_le_const zero_lt_one)
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + N)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      (fun _ _ h ↦ by omega)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  have hn := hN (n + N) (Nat.le_add_left N n)
  have hsqrt : (2 * R) ^ (n + N) / Real.sqrt ((n + N)! : ℝ) ≤ 1 := by
    have hsq : ((2 * R) ^ (n + N) / Real.sqrt ((n + N)! : ℝ)) ^ 2 =
        ((2 * R) ^ 2) ^ (n + N) / ((n + N)! : ℝ) := by
      rw [div_pow, ← pow_mul, mul_comm (n + N) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa [hsq] using hn)
  calc R ^ (n + N) / Real.sqrt ((n + N)! : ℝ)
      = ((2 : ℝ)⁻¹) ^ (n + N) * ((2 * R) ^ (n + N) / Real.sqrt ((n + N)! : ℝ)) := by
        rw [mul_pow, mul_div_assoc', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow,
          one_mul]
    _ ≤ ((2 : ℝ)⁻¹) ^ (n + N) * 1 := by gcongr
    _ = ((2 : ℝ)⁻¹) ^ (n + N) := mul_one _

private theorem summable_norm_inner_fockNumberVec_of_mem_numberOp_domain {Φ : SymFock ℂ}
    (hΦ : Φ ∈ (numberOp (H := ℂ)).domain) :
    Summable (fun m : ℕ ↦ ‖⟪numberState m, Φ⟫_ℂ‖) ∧
      ∑' m : ℕ, ‖⟪numberState m, Φ⟫_ℂ‖ ≤
        (∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹) + ‖numberOp ⟨Φ, hΦ⟩‖ ^ 2 + ‖Φ‖ ^ 2 := by
  have hs_inv : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
      fun m ↦ by push_cast; rfl
  have hs_num : Summable (fun m : ℕ ↦ ‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ ^ 2) := by
    have h := (lp.memℓp (numberOp ⟨Φ, hΦ⟩)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h.congr fun m ↦ by rw [norm_apply_eq_norm_inner_numberState]
  have hs_phi : Summable (fun m : ℕ ↦ ‖⟪numberState m, Φ⟫_ℂ‖ ^ 2) := by
    have h := (lp.memℓp Φ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h.congr fun m ↦ by rw [norm_apply_eq_norm_inner_numberState]
  have hmaj : ∀ m : ℕ, ‖⟪numberState m, Φ⟫_ℂ‖ ≤
      ((m + 1 : ℝ) ^ 2)⁻¹ + ‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ ^ 2 +
        ‖⟪numberState m, Φ⟫_ℂ‖ ^ 2 := fun m ↦ by
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    have hfa : (m : ℂ) * ⟪numberState m, Φ⟫_ℂ = ⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ := by
      have hs := (isSelfAdjoint_numberOp (H := ℂ)).isFormalAdjoint
        ⟨fockNumberVec m, fockNumberVec_mem_numberOp_domain m⟩ ⟨Φ, hΦ⟩
      dsimp only at hs
      rw [numberOp_fockNumberVec, inner_smul_left, Complex.conj_natCast, ← numberState_def] at hs
      exact hs
    have hbm : (m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖ ≤
        ‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ + ‖⟪numberState m, Φ⟫_ℂ‖ := by
      rw [add_mul, one_mul, ← hfa, norm_mul, Complex.norm_natCast]
    have hsq : ((m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖) ^ 2 ≤
        2 * (‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ ^ 2 + ‖⟪numberState m, Φ⟫_ℂ‖ ^ 2) := by
      calc ((m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖) ^ 2
          ≤ (‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ + ‖⟪numberState m, Φ⟫_ℂ‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbm 2
        _ ≤ _ := by
            nlinarith [sq_nonneg (‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ - ‖⟪numberState m, Φ⟫_ℂ‖)]
    have ham : ‖⟪numberState m, Φ⟫_ℂ‖ =
        (m + 1 : ℝ)⁻¹ * ((m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖) := by
      field_simp [hm_pos.ne']
    have hin : (m + 1 : ℝ)⁻¹ * ((m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖) ≤
        ((m + 1 : ℝ)⁻¹) ^ 2 + (((m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖) ^ 2) / 2 := by
      nlinarith [sq_nonneg ((m + 1 : ℝ)⁻¹ - (m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖)]
    calc ‖⟪numberState m, Φ⟫_ℂ‖
        = (m + 1 : ℝ)⁻¹ * ((m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖) := ham
      _ ≤ ((m + 1 : ℝ)⁻¹) ^ 2 + (((m + 1 : ℝ) * ‖⟪numberState m, Φ⟫_ℂ‖) ^ 2) / 2 := hin
      _ ≤ ((m + 1 : ℝ) ^ 2)⁻¹ +
            (‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ ^ 2 + ‖⟪numberState m, Φ⟫_ℂ‖ ^ 2) := by
          rw [← inv_pow]; linarith [hsq]
      _ = ((m + 1 : ℝ) ^ 2)⁻¹ + ‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ ^ 2 +
            ‖⟪numberState m, Φ⟫_ℂ‖ ^ 2 := by ring
  have hs_bound : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 2)⁻¹ +
      ‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ ^ 2 + ‖⟪numberState m, Φ⟫_ℂ‖ ^ 2) :=
    (hs_inv.add hs_num).add hs_phi
  have hs : Summable (fun m : ℕ ↦ ‖⟪numberState m, Φ⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj hs_bound
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum hmaj hs_bound
  have h1 : ∑' m : ℕ, ‖⟪numberState m, numberOp ⟨Φ, hΦ⟩⟫_ℂ‖ ^ 2 = ‖numberOp ⟨Φ, hΦ⟩‖ ^ 2 := by
    simpa only [numberState_def] using tsum_norm_sq_inner_fockNumberVec (numberOp ⟨Φ, hΦ⟩)
  have h2 : ∑' m : ℕ, ‖⟪numberState m, Φ⟫_ℂ‖ ^ 2 = ‖Φ‖ ^ 2 := by
    simpa only [numberState_def] using tsum_norm_sq_inner_fockNumberVec Φ
  rw [hs_inv.add hs_num |>.tsum_add hs_phi, hs_inv.tsum_add hs_num, h1, h2] at hle
  exact hle

private theorem annihilOp_one_congr_sn {X Y : SymFock ℂ}
    (hX : X ∈ (numberOpSqrt (H := ℂ)).domain) (hY : Y ∈ (numberOpSqrt (H := ℂ)).domain)
    (h : X = Y) : annihilOp (1 : ℂ) ⟨X, hX⟩ = annihilOp (1 : ℂ) ⟨Y, hY⟩ := by subst h; rfl

private theorem norm_numberOp_weylOp_numberState_le (u : ℂ) (n : ℕ) :
    ‖numberOp ⟨weylOp u (numberState n),
        weylOp_mem_numberOp_domain u (numberState_mem_numberOp_domain n)⟩‖ ^ 2 ≤
      4 * (1 + ‖u‖) ^ 4 * ((n + 1 : ℝ) ^ 2) := by
  have hn_d : numberState n ∈ (numberOp (H := ℂ)).domain := numberState_mem_numberOp_domain n
  have hn_s : numberState n ∈ (numberOpSqrt (H := ℂ)).domain :=
    numberOp_domain_le_numberOpSqrt_domain hn_d
  have hWn : weylOp u (numberState n) ∈ (numberOp (H := ℂ)).domain :=
    weylOp_mem_numberOp_domain u hn_d
  let hWns : weylOp u (numberState n) ∈ (numberOpSqrt (H := ℂ)).domain :=
    numberOp_domain_le_numberOpSqrt_domain hWn
  have hcreate_eq :
      createOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨weylOp u (numberState n), hWns⟩,
          annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hWn⟩ =
        numberOp ⟨weylOp u (numberState n), hWn⟩ :=
    createOp_annihilOp_eq_numberOp hWn
  have hsq := norm_sq_createOp (1 : ℂ)
    ⟨annihilOp (1 : ℂ) ⟨weylOp u (numberState n), hWns⟩,
      annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hWn⟩
  dsimp only at hsq
  rw [norm_one, one_pow, one_mul] at hsq
  have hns : ‖numberOp ⟨weylOp u (numberState n),
        weylOp_mem_numberOp_domain u (numberState_mem_numberOp_domain n)⟩‖ ^ 2 =
      ‖annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨weylOp u (numberState n), hWns⟩,
          annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hWn⟩‖ ^ 2 +
        ‖annihilOp (1 : ℂ) ⟨weylOp u (numberState n), hWns⟩‖ ^ 2 :=
    (congrArg (fun x ↦ ‖x‖ ^ 2) hcreate_eq.symm).trans hsq
  have hbog1 := congrArg (weylOp u)
    (weylOp_symm_annihilOp_weylOp u (1 : ℂ) ⟨numberState n, hn_s⟩)
  rw [LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply, map_one, mul_one] at hbog1
  have hX : annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩ + u • numberState n ∈
      (numberOpSqrt (H := ℂ)).domain :=
    Submodule.add_mem _ (annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hn_d)
      (Submodule.smul_mem _ _ hn_s)
  have hbog2 := congrArg (weylOp u) (weylOp_symm_annihilOp_weylOp u (1 : ℂ) ⟨_, hX⟩)
  rw [LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply, map_one, mul_one] at hbog2
  have ha_le : ‖annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩‖ ≤ n + 1 := by
    cases n with
    | zero =>
      rw [annihilOp_one_congr_sn _ (fockNumberVec_mem_numberOpSqrt_domain 0) (numberState_def 0),
        annihilOp_fockNumberVec_zero, norm_zero]
      positivity
    | succ m =>
      rw [annihilOp_one_congr_sn _ (fockNumberVec_mem_numberOpSqrt_domain (m + 1))
          (numberState_def (m + 1)),
        annihilOp_fockNumberVec_succ, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_fockNumberVec, mul_one]
      have hs : Real.sqrt (m + 1 : ℝ) ≤ m + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      push_cast; linarith
  have hnorm1 : ‖annihilOp (1 : ℂ) ⟨weylOp u (numberState n), hWns⟩‖ ≤
      (1 + ‖u‖) * (n + 1 : ℝ) := by
    rw [hbog1, (weylOp u).norm_map]
    calc ‖annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩ + u • numberState n‖
        ≤ ‖annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩‖ + ‖u • numberState n‖ := norm_add_le _ _
      _ = ‖annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩‖ + ‖u‖ := by
          rw [norm_smul, norm_numberState, mul_one]
      _ ≤ (n + 1 : ℝ) + ‖u‖ * (n + 1 : ℝ) := by
          gcongr
          exact le_mul_of_one_le_right (norm_nonneg u)
            (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      _ = (1 + ‖u‖) * (n + 1 : ℝ) := by ring
  have hnorm2 : ‖annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨weylOp u (numberState n), hWns⟩,
      annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hWn⟩‖ ≤
      (1 + ‖u‖) ^ 2 * (n + 1 : ℝ) := by
    have hcong := annihilOp_one_congr_sn (annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hWn)
      (weylOp_mem_numberOpSqrt_domain u hX) hbog1
    rw [hcong, hbog2, (weylOp u).norm_map]
    have hsplit : annihilOp (1 : ℂ) ⟨_, hX⟩ =
        annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩,
          annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hn_d⟩ +
          u • annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩ := by
      have hlin := (annihilOpLinear (1 : ℂ)).map_add
        ⟨annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩,
          annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hn_d⟩
        (u • ⟨numberState n, hn_s⟩)
      rw [(annihilOpLinear (1 : ℂ)).map_smul] at hlin
      exact hlin
    have haa : ‖annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩,
        annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hn_d⟩‖ ≤ n + 1 := by
      have hq := norm_annihilOp_annihilOp_le (fockNumberVec_mem_numberOp_domain n)
      rw [numberOp_fockNumberVec, norm_smul, Complex.norm_natCast, norm_fockNumberVec,
        mul_one] at hq
      have hcong2 : annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩,
          annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hn_d⟩ =
          annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨fockNumberVec n,
              fockNumberVec_mem_numberOpSqrt_domain n⟩,
            annihilOp_mem_numberOpSqrt_domain (1 : ℂ) (fockNumberVec_mem_numberOp_domain n)⟩ :=
        annihilOp_one_congr_sn _ _ (congrArg (fun x ↦ (x : SymFock ℂ))
          (annihilOp_one_congr_sn _ _ (numberState_def n)))
      rw [hcong2]; linarith
    have hlhs_eq :
        ‖annihilOp (1 : ℂ) ⟨_, hX⟩ +
            u • (⟨annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩ + u • numberState n, hX⟩ :
              (numberOpSqrt (H := ℂ)).domain).1‖ =
          ‖(annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩,
                annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hn_d⟩ +
              u • annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩) +
            u • (annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩ + u • numberState n)‖ :=
      congrArg (fun z ↦ ‖z + u • (annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩ +
        u • numberState n)‖) hsplit
    refine le_trans hlhs_eq.le ?_
    calc ‖(annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩,
              annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hn_d⟩ +
            u • annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩) +
          u • (annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩ + u • numberState n)‖
        ≤ ‖annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩,
              annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hn_d⟩‖ +
            ‖u‖ * ‖annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩‖ +
            (‖u‖ * (‖annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩‖ + ‖u‖ * ‖numberState n‖)) := by
          grw [norm_add_le, norm_add_le, norm_smul, norm_smul, norm_add_le, norm_smul]
      _ ≤ (n + 1 : ℝ) + ‖u‖ * (n + 1 : ℝ) + ‖u‖ * ((n + 1 : ℝ) + ‖u‖ * (n + 1 : ℝ)) := by
          rw [norm_numberState, mul_one]
          have h1u_mul : ‖u‖ ≤ ‖u‖ * (n + 1 : ℝ) :=
            le_mul_of_one_le_right (norm_nonneg u) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
          have h3 : ‖u‖ * (‖annihilOp (1 : ℂ) ⟨numberState n, hn_s⟩‖ + ‖u‖) ≤
              ‖u‖ * ((n + 1 : ℝ) + ‖u‖ * (n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add ha_le h1u_mul) (norm_nonneg u)
          linarith [haa, mul_le_mul_of_nonneg_left ha_le (norm_nonneg u), h3]
      _ = (1 + ‖u‖) ^ 2 * (n + 1 : ℝ) := by ring
  have h1sq := pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
  have h2sq := pow_le_pow_left₀ (norm_nonneg _) hnorm2 2
  rw [hns]
  have h1u : (1 + ‖u‖) ^ 2 ≤ (1 + ‖u‖) ^ 4 := by
    have : 1 ≤ (1 + ‖u‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg u])
    nlinarith [sq_nonneg (1 + ‖u‖)]
  calc ‖annihilOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨weylOp u (numberState n), hWns⟩,
          annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hWn⟩‖ ^ 2 +
        ‖annihilOp (1 : ℂ) ⟨weylOp u (numberState n), hWns⟩‖ ^ 2
      ≤ ((1 + ‖u‖) ^ 2 * (n + 1 : ℝ)) ^ 2 + ((1 + ‖u‖) * (n + 1 : ℝ)) ^ 2 :=
        add_le_add h2sq h1sq
    _ = ((1 + ‖u‖) ^ 4 + (1 + ‖u‖) ^ 2) * (n + 1 : ℝ) ^ 2 := by ring
    _ ≤ (2 * (1 + ‖u‖) ^ 4) * (n + 1 : ℝ) ^ 2 := by gcongr; linarith
    _ ≤ 4 * (1 + ‖u‖) ^ 4 * (n + 1 : ℝ) ^ 2 := by
        have : 0 ≤ (1 + ‖u‖) ^ 4 * (n + 1 : ℝ) ^ 2 := by positivity
        linarith

/-- Repaired double-series expansion of `|α, ζ⟩_σ` in number states `|m⟩` (L822–828), proved as
an unconditionally convergent `HasSum` over `ℕ × ℕ` with the corrected `1 / √(m!)` coefficient. -/
theorem hasSum_modifiedStretchedCoherentState_numberState_prod (σ : ℝ) {α : ℂ} (hα : α ≠ 0)
    (ζ : ℂ) :
    HasSum
      (fun p : ℕ × ℕ ↦
        (Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ))) *
          Complex.exp (-((‖ζ‖ ^ (2 * σ) + ‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (ζ ^ ((σ : ℂ) * p.1) / ((Real.sqrt (p.2 ! : ℝ) : ℝ) : ℂ)) *
          (α ^ (σ : ℂ)) ^ ((p.2 : ℤ) - p.1) *
          (Polynomial.genLaguerre ℂ ((p.2 : ℂ) - p.1) p.1).eval
            ((‖α‖ ^ (2 * σ) : ℝ) : ℂ)) • numberState p.2)
      (modifiedStretchedCoherentState σ α ζ) := by
  let ph : ℂ :=
    Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ)))
  let ez : ℂ := Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2)
  let ea : ℂ := Complex.exp (-((‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2)
  let f : ℕ → ℕ → SymFock ℂ := fun n m ↦
    (ph * Complex.exp (-((‖ζ‖ ^ (2 * σ) + ‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
      (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ)) *
      (α ^ (σ : ℂ)) ^ ((m : ℤ) - n) *
      (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖α‖ ^ (2 * σ) : ℝ) : ℂ)) •
      numberState m
  have hez_eq : ez * ea = Complex.exp (-((‖ζ‖ ^ (2 * σ) + ‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2) := by
    dsimp only [ez, ea]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrow : ∀ n : ℕ, HasSum (fun m : ℕ ↦ f n m)
      ((ph * ez * (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ))) •
        stretchedDisplacedNumberState σ α n) := fun n ↦ by
    have hs := (hasSum_stretchedDisplacedNumberState σ hα n).const_smul
      (ph * ez * (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ)))
    refine hs.congr_fun fun m ↦ ?_
    dsimp only [f]
    rw [smul_smul, ← hez_eq]
    congr 1
    have hsn : ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
    have hsm : ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne'
    dsimp only [ea]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div, cpow_intCast_mul_eq σ hα, neg_div]
    simp only [Int.cast_sub, Int.cast_natCast]
    field_simp [hsn, hsm]
  have hf_norm : ∀ n m : ℕ,
      ‖f n m‖ = ‖ph * ez‖ * (‖ζ‖ ^ (σ * n) / Real.sqrt (n ! : ℝ)) *
        ‖⟪numberState m, stretchedDisplacedNumberState σ α n⟫_ℂ‖ := fun n m ↦ by
    have hterm : f n m =
        (ph * ez * (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ))) •
          (⟪numberState m, stretchedDisplacedNumberState σ α n⟫_ℂ • numberState m) := by
      dsimp only [f]
      rw [stretchedDisplacedNumberState_def,
        inner_numberState_stretchedDisplacement_numberState_of_ne_zero σ hα m n,
        cpow_intCast_mul_eq σ hα, smul_smul, ← hez_eq]
      congr 1
      have hsn : ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
      have hsm : ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne'
      dsimp only [ea]
      rw [Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div, neg_div]
      field_simp [hsn, hsm]
    rw [hterm, norm_smul, norm_smul, norm_numberState, mul_one, norm_mul, norm_div,
      ← cpow_natCast_mul_eq, norm_pow, norm_cpow_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.rpow_natCast (‖ζ‖ ^ σ) n,
      ← Real.rpow_mul (norm_nonneg ζ), mul_assoc]
  let C0 : ℝ := ∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹
  let C1 : ℝ := C0 + 4 * (1 + ‖α ^ (σ : ℂ)‖) ^ 4 + 1
  have hrow_sum : ∀ n : ℕ, Summable (fun m : ℕ ↦ ‖f n m‖) ∧
      ∑' m : ℕ, ‖f n m‖ ≤
        ‖ph * ez‖ * C1 * ((4 * ‖ζ‖ ^ σ) ^ n / Real.sqrt (n ! : ℝ)) := fun n ↦ by
    have hn_dom : stretchedDisplacedNumberState σ α n ∈ (numberOp (H := ℂ)).domain := by
      rw [stretchedDisplacedNumberState_def, stretchedDisplacement_def]
      exact weylOp_mem_numberOp_domain (α ^ (σ : ℂ)) (numberState_mem_numberOp_domain n)
    obtain ⟨hs_m, hts_m⟩ := summable_norm_inner_fockNumberVec_of_mem_numberOp_domain hn_dom
    have hnorm_st : ‖stretchedDisplacedNumberState σ α n‖ ^ 2 = 1 := by
      rw [stretchedDisplacedNumberState_def, norm_stretchedDisplacement, norm_numberState, one_pow]
    have hsub : (⟨stretchedDisplacedNumberState σ α n, hn_dom⟩ : (numberOp (H := ℂ)).domain) =
        ⟨weylOp (α ^ (σ : ℂ)) (numberState n),
          weylOp_mem_numberOp_domain (α ^ (σ : ℂ)) (numberState_mem_numberOp_domain n)⟩ :=
      Subtype.ext (by dsimp only; rw [stretchedDisplacedNumberState_def, stretchedDisplacement_def])
    have hnum_le : ‖numberOp ⟨stretchedDisplacedNumberState σ α n, hn_dom⟩‖ ^ 2 ≤
        4 * (1 + ‖α ^ (σ : ℂ)‖) ^ 4 * (n + 1 : ℝ) ^ 2 := by
      rw [hsub]; exact norm_numberOp_weylOp_numberState_le (α ^ (σ : ℂ)) n
    have hts_le : ∑' m : ℕ, ‖⟪numberState m, stretchedDisplacedNumberState σ α n⟫_ℂ‖ ≤
        C1 * (n + 1 : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 :=
        one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      have hC0 : 0 ≤ C0 := tsum_nonneg fun _ ↦ by positivity
      have hC0_le : C0 ≤ C0 * (n + 1 : ℝ) ^ 2 := le_mul_of_one_le_right hC0 h1
      have h1_le : (1 : ℝ) ≤ 1 * (n + 1 : ℝ) ^ 2 := by linarith
      calc ∑' m : ℕ, ‖⟪numberState m, stretchedDisplacedNumberState σ α n⟫_ℂ‖
          ≤ C0 + 4 * (1 + ‖α ^ (σ : ℂ)‖) ^ 4 * (n + 1 : ℝ) ^ 2 + 1 := by
            simpa only [C0, hnorm_st] using hts_m.trans (by linarith [hnum_le])
        _ ≤ C0 * (n + 1 : ℝ) ^ 2 + 4 * (1 + ‖α ^ (σ : ℂ)‖) ^ 4 * (n + 1 : ℝ) ^ 2 +
              1 * (n + 1 : ℝ) ^ 2 := by linarith [hC0_le, h1_le]
        _ = C1 * (n + 1 : ℝ) ^ 2 := by dsimp only [C1]; ring
    have hs_fn : Summable (fun m : ℕ ↦ ‖f n m‖) := by
      simp_rw [hf_norm]
      exact hs_m.mul_left _
    refine ⟨hs_fn, ?_⟩
    simp_rw [hf_norm, tsum_mul_left]
    have hzeta : ‖ζ‖ ^ (σ * n) = (‖ζ‖ ^ σ) ^ n := by
      rw [← Real.rpow_natCast (‖ζ‖ ^ σ) n, ← Real.rpow_mul (norm_nonneg ζ)]
    have hn2 : (n + 1 : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
      have h2 : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
      calc (n + 1 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have hC1 : 0 ≤ C1 := by
      have hC0 : 0 ≤ C0 := tsum_nonneg fun _ ↦ by positivity
      dsimp only [C1]; positivity
    calc ‖ph * ez‖ * (‖ζ‖ ^ (σ * n) / Real.sqrt (n ! : ℝ)) *
          ∑' m : ℕ, ‖⟪numberState m, stretchedDisplacedNumberState σ α n⟫_ℂ‖
        ≤ ‖ph * ez‖ * ((‖ζ‖ ^ σ) ^ n / Real.sqrt (n ! : ℝ)) * (C1 * (n + 1 : ℝ) ^ 2) := by
          rw [hzeta]; gcongr
      _ ≤ ‖ph * ez‖ * ((‖ζ‖ ^ σ) ^ n / Real.sqrt (n ! : ℝ)) * (C1 * (4 : ℝ) ^ n) := by
          gcongr
      _ = ‖ph * ez‖ * C1 * ((4 * ‖ζ‖ ^ σ) ^ n / Real.sqrt (n ! : ℝ)) := by
          rw [mul_pow]; ring
  have hs_outer : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖f n m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (hrow_sum n).2)
      ((summable_rpow_div_sqrt_factorial_sn (by positivity : 0 ≤ 4 * ‖ζ‖ ^ σ)).mul_left _)
  have hs_prod_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)
      fun _ ↦ norm_nonneg _).mpr ⟨fun n ↦ (hrow_sum n).1, hs_outer⟩
  have hs_prod : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := hs_prod_norm.of_norm
  have hts : (∑' p : ℕ × ℕ, f p.1 p.2) = modifiedStretchedCoherentState σ α ζ := by
    rw [hs_prod.tsum_prod' fun n ↦ (hrow n).summable]
    have hcon : (fun n : ℕ ↦ ∑' m : ℕ, f n m) = fun n : ℕ ↦
        (ph * ez * (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ))) •
          stretchedDisplacedNumberState σ α n :=
      funext fun n ↦ (hrow n).tsum_eq
    rw [hcon]
    exact (hasSum_modifiedStretchedCoherentState_displacedNumber σ α ζ).tsum_eq
  rw [← hts]
  exact hs_prod.hasSum

/-- Outer-then-inner iterated `HasSum` form of the repaired L822–828 expansion (`α ≠ 0`). -/
theorem hasSum_modifiedStretchedCoherentState_numberState_iterated (σ : ℝ) {α : ℂ} (hα : α ≠ 0)
    (ζ : ℂ) :
    HasSum
      (fun n : ℕ ↦ ∑' m : ℕ,
        (Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ))) *
          Complex.exp (-((‖ζ‖ ^ (2 * σ) + ‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ)) *
          (α ^ (σ : ℂ)) ^ ((m : ℤ) - n) *
          (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖α‖ ^ (2 * σ) : ℝ) : ℂ)) •
          numberState m)
      (modifiedStretchedCoherentState σ α ζ) := by
  refine (hasSum_modifiedStretchedCoherentState_displacedNumber σ α ζ).congr_fun fun n ↦ ?_
  let ph : ℂ :=
    Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ)))
  let ez : ℂ := Complex.exp (-((‖ζ‖ ^ (2 * σ) : ℝ) : ℂ) / 2)
  let ea : ℂ := Complex.exp (-((‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2)
  have hez_eq : ez * ea = Complex.exp (-((‖ζ‖ ^ (2 * σ) + ‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2) := by
    dsimp only [ez, ea]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrow : HasSum (fun m : ℕ ↦
        (ph * Complex.exp (-((‖ζ‖ ^ (2 * σ) + ‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ)) *
          (α ^ (σ : ℂ)) ^ ((m : ℤ) - n) *
          (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖α‖ ^ (2 * σ) : ℝ) : ℂ)) •
          numberState m)
      ((ph * ez * (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ))) •
        stretchedDisplacedNumberState σ α n) := by
    have hs := (hasSum_stretchedDisplacedNumberState σ hα n).const_smul
      (ph * ez * (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ)))
    refine hs.congr_fun fun m ↦ ?_
    rw [smul_smul, ← hez_eq]
    congr 1
    have hsn : ((Real.sqrt (n ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
    have hsm : ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne'
    dsimp only [ea]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div, cpow_intCast_mul_eq σ hα, neg_div]
    simp only [Int.cast_sub, Int.cast_natCast]
    field_simp [hsn, hsm]
  exact hrow.tsum_eq

/-- Iterated `tsum` form of the repaired L822–828 expansion (`α ≠ 0`). -/
theorem tsum_modifiedStretchedCoherentState_numberState_iterated (σ : ℝ) {α : ℂ} (hα : α ≠ 0)
    (ζ : ℂ) :
    modifiedStretchedCoherentState σ α ζ =
      ∑' n : ℕ, ∑' m : ℕ,
        (Complex.exp (conj (α ^ (σ : ℂ)) * ζ ^ (σ : ℂ) - α ^ (σ : ℂ) * conj (ζ ^ (σ : ℂ))) *
          Complex.exp (-((‖ζ‖ ^ (2 * σ) + ‖α‖ ^ (2 * σ) : ℝ) : ℂ) / 2) *
          (ζ ^ ((σ : ℂ) * n) / ((Real.sqrt (m ! : ℝ) : ℝ) : ℂ)) *
          (α ^ (σ : ℂ)) ^ ((m : ℤ) - n) *
          (Polynomial.genLaguerre ℂ ((m : ℂ) - n) n).eval ((‖α‖ ^ (2 * σ) : ℝ) : ℂ)) •
          numberState m :=
  (hasSum_modifiedStretchedCoherentState_numberState_iterated σ hα ζ).tsum_eq.symm

end Papers.arxiv_2302_07563
