module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Generalized degenerate stirling numbers arising from degenerate boson normal ordering",
   arXiv:2305.04302 (v1), https://arxiv.org/abs/2305.04302v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import Papers.arxiv_2305_04302.GeneralizedDegenerateStirling
public import Papers.arxiv_2305_04302.DegenerateRBell

/-!
# Smooth Fock Subspace, Bosonic Operators, and Normal Ordering

This module constructs the smooth Fock subspace `smoothFockSubmodule` inside
`SymmetricFock.SymFock ℂ`, the single-mode bosonic ladder and number endomorphisms `bosonAnnihil`,
`bosonCreate`, and `bosonNumber`, number states `numberState` and normalized coherent states
`smoothCoherentState`, canonical commutation and ladder relations, normal-ordering identities in
`Module.End ℂ smoothFockSubmodule`, degenerate falling-factorial operator pull-through identities,
and the classical coherent-state exponential generating function for `(a† a)_{n, λ}`, under
standard Lean axioms.

## Main declarations

- `smoothFockSubmodule`, `bosonAnnihil`, `bosonCreate`, `bosonNumber`, `numberState`,
  `smoothNumberState`, `smoothCoherentState`, `smoothVacuum`, `smoothExpVec`: smooth Fock
  subspace, single-mode bosonic operators, number states, and coherent states.
- `bosonAnnihil_mul_bosonCreate_sub`, `isWeylPair_bosonCreate_bosonAnnihil`,
  `bosonAnnihil_smoothNumberState`, `bosonCreate_smoothNumberState`,
  `bosonNumber_smoothNumberState`, `inner_numberState`, `bosonAnnihil_smoothCoherentState`,
  `hasSum_expVec_numberState`, `hasSum_coherentState_numberState`: canonical commutation relation,
  ladder relations, and number-state expansion of coherent states.
- `bosonNumber_pow_eq_sum_stirlingSecond`, `bosonNumber_degDescFactorial_eq_sum`,
  `boson_pow_normal_ordering`, `boson_genDegNormalOrder`, `eq_34_upper_bound_rs_counterexample`,
  `bosonNumber_add_degDescFactorial_eq_sum`: normal-ordering identities in
  `Module.End ℂ smoothFockSubmodule` and source-typo witness for the truncated upper bound.
- `degFactOp`, `bosonAnnihil_mul_degFactOp`, `bosonNumber_mul_degFactOp`, `degFactOp_succ'`,
  `degFactOp_sub_lam_eq_sum`, `coe_bosonCreate_pow_mul_bosonAnnihil_pow_apply`,
  `coe_degFactOp_bosonCreate_pow_mul_bosonAnnihil_pow_apply`: degenerate falling-factorial
  operator algebra and sector-wise actions.
- `inner_coherentState_bosonNumber_degDescFactorial`,
  `coherentState_bosonNumber_degExp_powerSeries`, `hasSum_coherentState_bosonNumber_degExp`,
  `tsum_coherentState_bosonNumber_degExp`: coherent-state expectation and exponential generating
  function of `(a† a)_{n, λ}`.

## Source correspondence

Source file: `main.tex` (`arXiv:2305.04302v1`):

- Section 1 (lines 79–101, 165–218): Eqs. (-2), (7)–(11)
  (`bosonNumber_pow_eq_sum_stirlingSecond`, `bosonAnnihil_mul_bosonCreate_sub`,
  `bosonAnnihil_smoothNumberState`, `bosonCreate_smoothNumberState`,
  `bosonNumber_smoothNumberState`, `inner_numberState`, `bosonNumber_degDescFactorial_eq_sum`,
  `boson_pow_normal_ordering`, `boson_genDegNormalOrder`).
- Section 2 (lines 227–234, 489–512, 595–600): Eqs. (13), (34)–(35), (41)
  (`hasSum_coherentState_numberState`, `boson_genDegNormalOrder`,
  `eq_34_upper_bound_rs_counterexample`, `coherentState_bosonNumber_degExp_powerSeries`,
  `hasSum_coherentState_bosonNumber_degExp`, `bosonNumber_add_degDescFactorial_eq_sum`).

## Formalization Notes

- Eq. (34) (`main.tex` line 498) prints the upper summation bound as $rs$ rather than $ns$;
  this fails for $n > r$ (`eq_34_upper_bound_rs_counterexample`).
-/

@[expose] public section

noncomputable section

open Complex Filter Finset PaperLib.SymmetricFock Polynomial Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal PowerSeries Topology

namespace Papers.arxiv_2305_04302

/-! ### 1. Smooth Fock Subspace and Single-Mode Bosonic Operators -/

section SmoothFock

private lemma mem_rpow_numberOp_addBounded_one_domain_iff' (p : ℝ) (Ψ : SymFock ℂ) :
    Ψ ∈ (((numberOp (H := ℂ)).addBounded 1).rpow
      ((numberOp (H := ℂ)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := ℂ)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
      p).domain ↔
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * p) * ‖Ψ n‖ ^ 2) := by
  rw [rpow_numberOp_addBounded_one_eq, fockWeightOp_domain, mem_fockWeightDomain_iff_summable]
  refine summable_congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
    show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]

/-- The smooth Fock subspace $\mathcal{F}^\infty(\mathbb{C}) =
\bigcap_{p \in \mathbb{N}} \mathcal{D}\bigl((N + 1)^{p/2}\bigr)$ of vectors with rapidly
decaying sector norms inside `SymFock ℂ`. -/
def smoothFockSubmodule : Submodule ℂ (SymFock ℂ) :=
  ⨅ p : ℕ, (((numberOp (H := ℂ)).addBounded 1).rpow
    ((numberOp (H := ℂ)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
    ((numberOp (H := ℂ)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
    ((p : ℝ) / 2)).domain

/-- Unfolding identity for `smoothFockSubmodule`. -/
theorem smoothFockSubmodule_def :
    smoothFockSubmodule =
      ⨅ p : ℕ, (((numberOp (H := ℂ)).addBounded 1).rpow
        ((numberOp (H := ℂ)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
        ((numberOp (H := ℂ)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
        ((p : ℝ) / 2)).domain := rfl

/-- Membership characterization for `smoothFockSubmodule` via spectral power domains. -/
theorem mem_smoothFockSubmodule_iff (Ψ : SymFock ℂ) :
    Ψ ∈ smoothFockSubmodule ↔
      ∀ p : ℕ, Ψ ∈ (((numberOp (H := ℂ)).addBounded 1).rpow
        ((numberOp (H := ℂ)).isSelfAdjoint_addBounded
          isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
        ((numberOp (H := ℂ)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
        ((p : ℝ) / 2)).domain := by
  rw [smoothFockSubmodule_def, Submodule.mem_iInf]

/-- Summability characterization for `smoothFockSubmodule`:
`Ψ ∈ smoothFockSubmodule` iff `∑_n (n + 1)^k ‖Ψ n‖^2 < ∞` for every `k : ℕ`. -/
theorem mem_smoothFockSubmodule_iff_summable (Ψ : SymFock ℂ) :
    Ψ ∈ smoothFockSubmodule ↔
      ∀ k : ℕ, Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * ‖Ψ n‖ ^ 2) := by
  rw [mem_smoothFockSubmodule_iff]
  refine forall_congr' fun k ↦ ?_
  rw [mem_rpow_numberOp_addBounded_one_domain_iff']
  refine summable_congr fun n ↦ ?_
  rw [show 2 * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]

/-- Inclusion of domains `smoothFockSubmodule ≤ (numberOp (H := ℂ)).domain`. -/
theorem smoothFockSubmodule_le_numberOp_domain :
    smoothFockSubmodule ≤ (numberOp (H := ℂ)).domain := fun Ψ hΨ ↦ by
  rw [mem_numberOp_domain_iff]
  have hs := (mem_smoothFockSubmodule_iff_summable Ψ).mp hΨ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
  have hle : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Inclusion of domains `smoothFockSubmodule ≤ (numberOpSqrt (H := ℂ)).domain`. -/
theorem smoothFockSubmodule_le_numberOpSqrt_domain :
    smoothFockSubmodule ≤ (numberOpSqrt (H := ℂ)).domain :=
  smoothFockSubmodule_le_numberOp_domain.trans numberOp_domain_le_numberOpSqrt_domain

/-- Every exponential vector `expVec z` belongs to `smoothFockSubmodule`. -/
theorem expVec_mem_smoothFockSubmodule (z : ℂ) : expVec z ∈ smoothFockSubmodule :=
  (mem_smoothFockSubmodule_iff _).mpr fun p ↦
    expVec_mem_numberOp_addBounded_one_rpow_domain ((p : ℝ) / 2) z

/-- Every normalized coherent state `coherentState z` belongs to `smoothFockSubmodule`. -/
theorem coherentState_mem_smoothFockSubmodule (z : ℂ) : coherentState z ∈ smoothFockSubmodule := by
  rw [coherentState_def]; exact smoothFockSubmodule.smul_mem _ (expVec_mem_smoothFockSubmodule z)

/-- Every single-sector vector `sectorIncl n ψ` belongs to `smoothFockSubmodule`. -/
theorem sectorIncl_mem_smoothFockSubmodule (n : ℕ) (ψ : SymSector ℂ n) :
    sectorIncl n ψ ∈ smoothFockSubmodule := by
  rw [mem_smoothFockSubmodule_iff_summable]
  intro k
  refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
  rw [Finset.mem_singleton] at hm
  rw [sectorIncl_apply_of_ne hm, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- The Fock vacuum belongs to `smoothFockSubmodule`. -/
theorem vacuum_mem_smoothFockSubmodule : (vacuum : SymFock ℂ) ∈ smoothFockSubmodule := by
  rw [vacuum_def]; exact sectorIncl_mem_smoothFockSubmodule 0 _

/-- The $m$-th normalized number state $|m\rangle \in \mathcal{F}_s(\mathbb{C})$. -/
def numberState (m : ℕ) : SymFock ℂ := sectorIncl m (symPow m (1 : ℂ))

/-- Unfolding identity for `numberState`. -/
theorem numberState_def (m : ℕ) : numberState m = sectorIncl m (symPow m (1 : ℂ)) := rfl

/-- The $0$-th number state is the Fock vacuum: $|0\rangle = \Omega$. -/
@[simp, grind =] theorem numberState_zero : numberState 0 = (vacuum : SymFock ℂ) := by
  rw [numberState_def, vacuum_def, symPow_zero_eq_const (1 : ℂ) (0 : ℂ)]

/-- Sector evaluation of `numberState m` at sector `m`. -/
@[simp, grind =] theorem numberState_apply_same (m : ℕ) : numberState m m = symPow m (1 : ℂ) :=
  sectorIncl_apply_same m _

/-- Sector evaluation of `numberState m` away from sector `m`. -/
theorem numberState_apply_of_ne {m k : ℕ} (h : k ≠ m) : numberState m k = 0 :=
  sectorIncl_apply_of_ne h _

/-- Every number state `numberState m` has unit norm. -/
@[simp, grind =] theorem norm_numberState (m : ℕ) : ‖numberState m‖ = 1 := by
  rw [numberState_def, norm_sectorIncl, norm_symPow, norm_one, one_pow]

/-- Every number state `numberState m` is nonzero. -/
@[simp] theorem numberState_ne_zero (m : ℕ) : numberState m ≠ 0 := by
  intro h; have hn := norm_numberState m; rw [h, norm_zero] at hn; norm_num at hn

/-- Every number state `numberState m` belongs to `smoothFockSubmodule`. -/
theorem numberState_mem_smoothFockSubmodule (m : ℕ) : numberState m ∈ smoothFockSubmodule :=
  sectorIncl_mem_smoothFockSubmodule m _

/-- `annihilOp 1` preserves `smoothFockSubmodule`. -/
theorem annihilOp_one_mem_smoothFockSubmodule {Ψ : SymFock ℂ} (hΨ : Ψ ∈ smoothFockSubmodule) :
    annihilOp (1 : ℂ) ⟨Ψ, smoothFockSubmodule_le_numberOpSqrt_domain hΨ⟩ ∈
      smoothFockSubmodule := by
  rw [mem_smoothFockSubmodule_iff]
  intro p
  have hΨ_succ : Ψ ∈ (((numberOp (H := ℂ)).addBounded 1).rpow
      ((numberOp (H := ℂ)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := ℂ)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
      (((p : ℝ) + 1) / 2)).domain := by
    have hp1 := (mem_smoothFockSubmodule_iff Ψ).mp hΨ (p + 1)
    rwa [show ((p + 1 : ℕ) : ℝ) / 2 = ((p : ℝ) + 1) / 2 by push_cast; ring] at hp1
  exact (norm_rpow_numberOp_addBounded_one_annihilOp_le (Nat.cast_nonneg p) (1 : ℂ) hΨ_succ).2.1

/-- `createOp 1` preserves `smoothFockSubmodule`. -/
theorem createOp_one_mem_smoothFockSubmodule {Ψ : SymFock ℂ} (hΨ : Ψ ∈ smoothFockSubmodule) :
    createOp (1 : ℂ) ⟨Ψ, smoothFockSubmodule_le_numberOpSqrt_domain hΨ⟩ ∈
      smoothFockSubmodule := by
  rw [mem_smoothFockSubmodule_iff]
  intro p
  have hΨ_succ : Ψ ∈ (((numberOp (H := ℂ)).addBounded 1).rpow
      ((numberOp (H := ℂ)).isSelfAdjoint_addBounded isSelfAdjoint_numberOp (IsSelfAdjoint.one _))
      ((numberOp (H := ℂ)).isNonnegative_addBounded isNonnegative_numberOp zero_le_one)
      (((p : ℝ) + 1) / 2)).domain := by
    have hp1 := (mem_smoothFockSubmodule_iff Ψ).mp hΨ (p + 1)
    rwa [show ((p + 1 : ℕ) : ℝ) / 2 = ((p : ℝ) + 1) / 2 by push_cast; ring] at hp1
  exact (norm_rpow_numberOp_addBounded_one_createOp_le (Nat.cast_nonneg p) (1 : ℂ) hΨ_succ).2.1

/-- `numberOp` preserves `smoothFockSubmodule`. -/
theorem numberOp_mem_smoothFockSubmodule {Ψ : SymFock ℂ} (hΨ : Ψ ∈ smoothFockSubmodule) :
    numberOp ⟨Ψ, smoothFockSubmodule_le_numberOp_domain hΨ⟩ ∈ smoothFockSubmodule := by
  rw [mem_smoothFockSubmodule_iff_summable]
  intro k
  have hs := (mem_smoothFockSubmodule_iff_summable Ψ).mp hΨ (k + 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
  rw [numberOp_apply, norm_smul, Complex.norm_natCast, mul_pow, ← mul_assoc]
  have hn_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  calc
    ((n : ℝ) + 1) ^ k * (n : ℝ) ^ 2 * ‖Ψ n‖ ^ 2
      ≤ ((n : ℝ) + 1) ^ k * ((n : ℝ) + 1) ^ 2 * ‖Ψ n‖ ^ 2 := by gcongr
    _ = ((n : ℝ) + 1) ^ (k + 2) * ‖Ψ n‖ ^ 2 := by rw [pow_add]

/-- Single-mode bosonic annihilation operator $a = a(1)$ on `smoothFockSubmodule`. -/
def bosonAnnihil : Module.End ℂ smoothFockSubmodule where
  toFun Ψ := ⟨annihilOp (1 : ℂ) ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩,
    annihilOp_one_mem_smoothFockSubmodule Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext ((annihilOp (1 : ℂ)).toFun.map_add
    ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩
    ⟨Φ.1, smoothFockSubmodule_le_numberOpSqrt_domain Φ.2⟩)
  map_smul' c Ψ := Subtype.ext ((annihilOp (1 : ℂ)).toFun.map_smul c
    ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩)

/-- Unfolding identity for `bosonAnnihil` on coerced Fock vectors. -/
theorem bosonAnnihil_def (Ψ : smoothFockSubmodule) :
    (bosonAnnihil Ψ : SymFock ℂ) =
      annihilOp (1 : ℂ) ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := rfl

@[simp, grind =] theorem coe_bosonAnnihil_apply (Ψ : smoothFockSubmodule) :
    (bosonAnnihil Ψ : SymFock ℂ) =
      annihilOp (1 : ℂ) ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := rfl

/-- Sector evaluation of `bosonAnnihil`. -/
theorem coe_bosonAnnihil_sector (Ψ : smoothFockSubmodule) (n : ℕ) :
    (bosonAnnihil Ψ : SymFock ℂ) n = annihilSector n (1 : ℂ) ((Ψ : SymFock ℂ) (n + 1)) := rfl

/-- Single-mode bosonic creation operator $a^\dag = a^*(1)$ on `smoothFockSubmodule`. -/
def bosonCreate : Module.End ℂ smoothFockSubmodule where
  toFun Ψ := ⟨createOp (1 : ℂ) ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩,
    createOp_one_mem_smoothFockSubmodule Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext ((createOp (1 : ℂ)).toFun.map_add
    ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩
    ⟨Φ.1, smoothFockSubmodule_le_numberOpSqrt_domain Φ.2⟩)
  map_smul' c Ψ := Subtype.ext ((createOp (1 : ℂ)).toFun.map_smul c
    ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩)

/-- Unfolding identity for `bosonCreate` on coerced Fock vectors. -/
theorem bosonCreate_def (Ψ : smoothFockSubmodule) :
    (bosonCreate Ψ : SymFock ℂ) =
      createOp (1 : ℂ) ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := rfl

@[simp, grind =] theorem coe_bosonCreate_apply (Ψ : smoothFockSubmodule) :
    (bosonCreate Ψ : SymFock ℂ) =
      createOp (1 : ℂ) ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := rfl

/-- Sector-0 evaluation of `bosonCreate`. -/
theorem coe_bosonCreate_sector_zero (Ψ : smoothFockSubmodule) :
    (bosonCreate Ψ : SymFock ℂ) 0 = 0 := rfl

/-- Sector-`(n + 1)` evaluation of `bosonCreate`. -/
theorem coe_bosonCreate_sector_succ (Ψ : smoothFockSubmodule) (n : ℕ) :
    (bosonCreate Ψ : SymFock ℂ) (n + 1) = createSector n (1 : ℂ) ((Ψ : SymFock ℂ) n) := rfl

/-- Single-mode bosonic number operator $N$ on `smoothFockSubmodule`. -/
def bosonNumber : Module.End ℂ smoothFockSubmodule where
  toFun Ψ := ⟨numberOp ⟨Ψ.1, smoothFockSubmodule_le_numberOp_domain Ψ.2⟩,
    numberOp_mem_smoothFockSubmodule Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext ((numberOp (H := ℂ)).toFun.map_add
    ⟨Ψ.1, smoothFockSubmodule_le_numberOp_domain Ψ.2⟩
    ⟨Φ.1, smoothFockSubmodule_le_numberOp_domain Φ.2⟩)
  map_smul' c Ψ := Subtype.ext ((numberOp (H := ℂ)).toFun.map_smul c
    ⟨Ψ.1, smoothFockSubmodule_le_numberOp_domain Ψ.2⟩)

/-- Unfolding identity for `bosonNumber` on coerced Fock vectors. -/
theorem bosonNumber_def (Ψ : smoothFockSubmodule) :
    (bosonNumber Ψ : SymFock ℂ) =
      numberOp ⟨Ψ.1, smoothFockSubmodule_le_numberOp_domain Ψ.2⟩ := rfl

@[simp, grind =] theorem coe_bosonNumber_apply (Ψ : smoothFockSubmodule) :
    (bosonNumber Ψ : SymFock ℂ) =
      numberOp ⟨Ψ.1, smoothFockSubmodule_le_numberOp_domain Ψ.2⟩ := rfl

/-- Sector evaluation of `bosonNumber`. -/
theorem coe_bosonNumber_sector (Ψ : smoothFockSubmodule) (n : ℕ) :
    (bosonNumber Ψ : SymFock ℂ) n = (n : ℂ) • (Ψ : SymFock ℂ) n := rfl

/-- The $m$-th number state viewed inside `smoothFockSubmodule`. -/
def smoothNumberState (m : ℕ) : smoothFockSubmodule :=
  ⟨numberState m, numberState_mem_smoothFockSubmodule m⟩

@[simp, grind =] theorem coe_smoothNumberState (m : ℕ) :
    (smoothNumberState m : SymFock ℂ) = numberState m := rfl

/-- The Fock vacuum viewed inside `smoothFockSubmodule`. -/
def smoothVacuum : smoothFockSubmodule := ⟨vacuum, vacuum_mem_smoothFockSubmodule⟩

@[simp, grind =] theorem coe_smoothVacuum :
    (smoothVacuum : SymFock ℂ) = (vacuum : SymFock ℂ) := rfl

/-- Identification `smoothNumberState 0 = smoothVacuum` inside `smoothFockSubmodule`. -/
@[grind =] theorem smoothNumberState_zero : smoothNumberState 0 = smoothVacuum :=
  Subtype.ext numberState_zero

/-- Exponential vector `expVec z` viewed inside `smoothFockSubmodule`. -/
def smoothExpVec (z : ℂ) : smoothFockSubmodule :=
  ⟨expVec z, expVec_mem_smoothFockSubmodule z⟩

@[simp, grind =] theorem coe_smoothExpVec (z : ℂ) :
    (smoothExpVec z : SymFock ℂ) = expVec z := rfl

/-- Normalized coherent state `coherentState z` viewed inside `smoothFockSubmodule`. -/
def smoothCoherentState (z : ℂ) : smoothFockSubmodule :=
  ⟨coherentState z, coherentState_mem_smoothFockSubmodule z⟩

@[simp, grind =] theorem coe_smoothCoherentState (z : ℂ) :
    (smoothCoherentState z : SymFock ℂ) = coherentState z := rfl

/-- Relationship `smoothCoherentState z = exp(-‖z‖^2 / 2) • smoothExpVec z`. -/
theorem smoothCoherentState_eq_smul_smoothExpVec (z : ℂ) :
    smoothCoherentState z = Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) • smoothExpVec z :=
  Subtype.ext (coherentState_def z)

/-- Nontriviality of `smoothFockSubmodule`. -/
instance instNontrivialSmoothFockSubmodule : Nontrivial smoothFockSubmodule :=
  ⟨⟨smoothVacuum, 0, fun h ↦ vacuum_ne_zero (congrArg Subtype.val h)⟩⟩

end SmoothFock

/-! ### 2. CCR, Ladder Relations, and Coherent-State Number-State Expansion -/

section BosonCCRAndStates

private theorem complex_inner_one_left (z : ℂ) : ⟪(1 : ℂ), z⟫_ℂ = z := by
  rw [RCLike.inner_apply, map_one, mul_one]

/-- On `SymSector ℂ (m + 1)`, `createSector m 1 ∘L annihilSector m 1 = (m + 1) • id`. -/
theorem createSector_comp_annihilSector_complex (m : ℕ) :
    createSector m (1 : ℂ) ∘L annihilSector m (1 : ℂ) =
      ((m + 1 : ℕ) : ℂ) • ContinuousLinearMap.id ℂ (SymSector ℂ (m + 1)) := by
  refine ext_symSector_clm fun g ↦ ?_
  have hsym : symPow (m + 1) g = (g ^ (m + 1)) • symPow (m + 1) (1 : ℂ) := by
    rw [← symPow_smul, smul_eq_mul, mul_one]
  have hsym_m : symPow m g = (g ^ m) • symPow m (1 : ℂ) := by
    rw [← symPow_smul, smul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hsq : ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) =
      ((m + 1 : ℕ) : ℂ) := by
    push_cast; exact_mod_cast Real.mul_self_sqrt hpos.le
  rw [ContinuousLinearMap.comp_apply, annihilSector_symPow, complex_inner_one_left,
    hsym_m, smul_smul, map_smul, createSector_symPow_self, smul_smul,
    smul_apply, ContinuousLinearMap.id_apply, hsym, smul_smul]
  congr 1
  calc
    ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * g * g ^ m * ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)
      = (((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
          (g ^ m * g) := by ring
    _ = ((m + 1 : ℕ) : ℂ) * g ^ (m + 1) := by rw [hsq, ← pow_succ]

/-- On `smoothFockSubmodule`, `bosonNumber = bosonCreate * bosonAnnihil`. -/
theorem bosonNumber_eq_bosonCreate_mul_bosonAnnihil :
    bosonNumber = bosonCreate * bosonAnnihil := by
  refine LinearMap.ext fun Ψ ↦ Subtype.ext (lp.ext (funext fun n ↦ ?_))
  rw [coe_bosonNumber_sector, mul_apply_eq_comp]
  cases n with
  | zero => simp
  | succ m =>
    rw [coe_bosonCreate_sector_succ, coe_bosonAnnihil_sector]
    have hc := DFunLike.congr_fun (createSector_comp_annihilSector_complex m)
      ((Ψ : SymFock ℂ) (m + 1))
    simpa [ContinuousLinearMap.comp_apply] using hc.symm

/-- **Bosonic canonical commutation relation** $[a, a^\dag] = a a^\dag - a^\dag a = 1$ in
`Module.End ℂ smoothFockSubmodule`. -/
theorem bosonAnnihil_mul_bosonCreate_sub :
    bosonAnnihil * bosonCreate - bosonCreate * bosonAnnihil =
      (1 : Module.End ℂ smoothFockSubmodule) := by
  refine LinearMap.ext fun Ψ ↦ Subtype.ext ?_
  have hccr := annihilOp_createOp_sub_createOp_annihilOp (1 : ℂ) (1 : ℂ)
    (smoothFockSubmodule_le_numberOp_domain Ψ.2)
  rw [complex_inner_one_left, one_smul] at hccr
  exact hccr

/-- `bosonCreate` and `bosonAnnihil` form a single-mode Weyl pair in
`Module.End ℂ smoothFockSubmodule`. -/
theorem isWeylPair_bosonCreate_bosonAnnihil :
    IsWeylPair (fun _ : Unit ↦ bosonCreate) (fun _ : Unit ↦ bosonAnnihil) := by
  rw [isWeylPair_iff]
  refine ⟨by rintro ⟨⟩ ⟨⟩; rfl, by rintro ⟨⟩ ⟨⟩; rfl,
    by rintro ⟨⟩ ⟨⟩ h; exact absurd rfl h,
    fun _ ↦ eq_add_of_sub_eq' bosonAnnihil_mul_bosonCreate_sub⟩

/-- Orthonormality of number states: $\langle m \mid n \rangle = \delta_{m, n}$. -/
@[simp, grind =] theorem inner_numberState (m n : ℕ) :
    ⟪numberState m, numberState n⟫_ℂ = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [numberState_def, inner_sectorIncl_left, sectorIncl_apply_same, inner_symPow,
      complex_inner_one_left, one_pow]
  · rw [numberState_def, numberState_def, inner_sectorIncl_left,
      show (sectorIncl n (symPow n (1 : ℂ))) m = 0 from sectorIncl_apply_of_ne h _,
      inner_zero_right]

/-- Action of `bosonAnnihil` on the Fock vacuum: $a |0\rangle = 0$. -/
@[simp, grind =] theorem bosonAnnihil_smoothVacuum :
    bosonAnnihil smoothVacuum = 0 := by
  refine Subtype.ext ?_
  rw [coe_bosonAnnihil_apply]
  have h : (⟨(smoothVacuum : SymFock ℂ),
      smoothFockSubmodule_le_numberOpSqrt_domain smoothVacuum.2⟩ :
      (annihilOp (1 : ℂ)).domain) = ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ := Subtype.ext rfl
  rw [h, annihilOp_vacuum]; rfl

/-- Action of `bosonAnnihil` on the $0$-th number state: $a |0\rangle = 0$. -/
@[simp, grind =] theorem bosonAnnihil_smoothNumberState_zero :
    bosonAnnihil (smoothNumberState 0) = 0 := by
  rw [smoothNumberState_zero, bosonAnnihil_smoothVacuum]

/-- Action of `bosonAnnihil` on the $(m + 1)$-th number state:
$a |m + 1\rangle = \sqrt{m + 1}\, |m\rangle$. -/
@[simp, grind =] theorem bosonAnnihil_smoothNumberState_succ (m : ℕ) :
    bosonAnnihil (smoothNumberState (m + 1)) =
      ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) • smoothNumberState m := by
  refine Subtype.ext (lp.ext (funext fun k ↦ ?_))
  rw [coe_bosonAnnihil_sector, coe_smoothNumberState, Submodule.coe_smul, lp.coeFn_smul,
    Pi.smul_apply, coe_smoothNumberState]
  rcases eq_or_ne k m with rfl | hne
  · rw [numberState_apply_same, numberState_apply_same, annihilSector_symPow,
      complex_inner_one_left, mul_one]; push_cast; rfl
  · rw [numberState_apply_of_ne (fun h ↦ hne (Nat.succ.inj h)), map_zero,
      numberState_apply_of_ne hne, smul_zero]

/-- Ladder relation $a |m\rangle = \sqrt{m}\, |m - 1\rangle$ on `smoothFockSubmodule`. -/
theorem bosonAnnihil_smoothNumberState (m : ℕ) :
    bosonAnnihil (smoothNumberState m) =
      ((Real.sqrt (m : ℝ) : ℝ) : ℂ) • smoothNumberState (m - 1) := by
  cases m with
  | zero => simp
  | succ k => simp

/-- Ladder relation $a^\dag |m\rangle = \sqrt{m + 1}\, |m + 1\rangle$ on `smoothFockSubmodule`. -/
@[simp, grind =] theorem bosonCreate_smoothNumberState (m : ℕ) :
    bosonCreate (smoothNumberState m) =
      ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) • smoothNumberState (m + 1) := by
  refine Subtype.ext (lp.ext (funext fun k ↦ ?_))
  rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, coe_smoothNumberState]
  cases k with
  | zero =>
    rw [coe_bosonCreate_sector_zero, numberState_apply_of_ne (Nat.succ_ne_zero m).symm, smul_zero]
  | succ j =>
    rw [coe_bosonCreate_sector_succ, coe_smoothNumberState]
    rcases eq_or_ne j m with rfl | hne
    · rw [numberState_apply_same, numberState_apply_same, createSector_symPow_self]; push_cast; rfl
    · rw [numberState_apply_of_ne hne, map_zero,
        numberState_apply_of_ne (fun h ↦ hne (Nat.succ.inj h)), smul_zero]

/-- Eigenvalue equation $N |m\rangle = m |m\rangle$ on `smoothFockSubmodule`. -/
@[simp, grind =] theorem bosonNumber_smoothNumberState (m : ℕ) :
    bosonNumber (smoothNumberState m) = (m : ℂ) • smoothNumberState m := by
  rw [bosonNumber_eq_bosonCreate_mul_bosonAnnihil, mul_apply_eq_comp]
  cases m with
  | zero => simp
  | succ k =>
    rw [bosonAnnihil_smoothNumberState_succ, map_smul, bosonCreate_smoothNumberState, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring

/-- Creation power generation of number states from the vacuum:
$(a^\dag)^n |0\rangle = \sqrt{n!}\, |n\rangle$. -/
theorem bosonCreate_pow_smoothVacuum (n : ℕ) :
    (bosonCreate ^ n) smoothVacuum =
      ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) • smoothNumberState n := by
  induction n with
  | zero => simp [smoothNumberState_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, bosonCreate_smoothNumberState, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, Nat.factorial_succ, Nat.cast_mul,
      Real.sqrt_mul (by positivity), mul_comm (Real.sqrt ((n + 1 : ℕ) : ℝ))]

/-- Iterated annihilation on number states:
$a^k |n\rangle = \sqrt{(n)_k}\, |n - k\rangle$. -/
theorem bosonAnnihil_pow_smoothNumberState (k n : ℕ) :
    (bosonAnnihil ^ k) (smoothNumberState n) =
      ((Real.sqrt (n.descFactorial k : ℝ) : ℝ) : ℂ) • smoothNumberState (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, bosonAnnihil_smoothNumberState, smul_smul,
      Nat.sub_sub]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul,
      mul_comm (n.descFactorial k), ← Nat.descFactorial_succ]

/-- Eigenvalue relation $a |z\rangle = z |z\rangle$ on `smoothFockSubmodule`. -/
@[simp, grind =] theorem bosonAnnihil_smoothCoherentState (z : ℂ) :
    bosonAnnihil (smoothCoherentState z) = z • smoothCoherentState z := by
  refine Subtype.ext ?_
  rw [coe_bosonAnnihil_apply]
  have h1 : (⟨(smoothCoherentState z : SymFock ℂ),
      smoothFockSubmodule_le_numberOpSqrt_domain (smoothCoherentState z).2⟩ :
      (annihilOp (1 : ℂ)).domain) =
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) • ⟨expVec z, expVec_mem_numberOpSqrt_domain z⟩ :=
    Subtype.ext (coherentState_def z)
  have h2 : annihilOp (1 : ℂ) (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) •
      ⟨expVec z, expVec_mem_numberOpSqrt_domain z⟩) =
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) •
        annihilOp (1 : ℂ) ⟨expVec z, expVec_mem_numberOpSqrt_domain z⟩ :=
    (annihilOp (1 : ℂ)).toFun.map_smul _ _
  rw [h1, h2, annihilOp_expVec, complex_inner_one_left, smul_comm, Submodule.coe_smul,
    coe_smoothCoherentState, coherentState_def]

/-- Iterated eigenvalue relation $a^k |z\rangle = z^k |z\rangle$ on `smoothFockSubmodule`. -/
@[simp, grind =] theorem bosonAnnihil_pow_smoothCoherentState (k : ℕ) (z : ℂ) :
    (bosonAnnihil ^ k) (smoothCoherentState z) = z ^ k • smoothCoherentState z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, bosonAnnihil_smoothCoherentState, smul_smul,
      ← pow_succ]

/-- Formal adjointness between `bosonAnnihil` and `bosonCreate` on `smoothFockSubmodule`. -/
theorem inner_bosonAnnihil_eq_inner_bosonCreate (Ψ Φ : smoothFockSubmodule) :
    ⟪(bosonAnnihil Ψ : SymFock ℂ), (Φ : SymFock ℂ)⟫_ℂ =
      ⟪(Ψ : SymFock ℂ), (bosonCreate Φ : SymFock ℂ)⟫_ℂ :=
  inner_annihilOp_eq_inner_createOp (1 : ℂ)
    ⟨Ψ.1, smoothFockSubmodule_le_numberOpSqrt_domain Ψ.2⟩
    ⟨Φ.1, smoothFockSubmodule_le_numberOpSqrt_domain Φ.2⟩

/-- Symmetric formal adjointness between `bosonCreate` and `bosonAnnihil`. -/
theorem inner_bosonCreate_eq_inner_bosonAnnihil (Ψ Φ : smoothFockSubmodule) :
    ⟪(bosonCreate Ψ : SymFock ℂ), (Φ : SymFock ℂ)⟫_ℂ =
      ⟪(Ψ : SymFock ℂ), (bosonAnnihil Φ : SymFock ℂ)⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_bosonAnnihil_eq_inner_bosonCreate Φ Ψ, inner_conj_symm]

/-- Iterated formal adjointness for `(bosonCreate ^ k * bosonAnnihil ^ k)`. -/
theorem inner_bosonCreate_pow_mul_bosonAnnihil_pow (k : ℕ) (Ψ Φ : smoothFockSubmodule) :
    ⟪(Ψ : SymFock ℂ), ((bosonCreate ^ k * bosonAnnihil ^ k) Φ : SymFock ℂ)⟫_ℂ =
      ⟪((bosonAnnihil ^ k) Ψ : SymFock ℂ), ((bosonAnnihil ^ k) Φ : SymFock ℂ)⟫_ℂ := by
  induction k generalizing Ψ Φ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ, mul_assoc bosonCreate, ← mul_assoc (bosonCreate ^ k),
      mul_apply_eq_comp, mul_apply_eq_comp, ← inner_bosonAnnihil_eq_inner_bosonCreate, ih,
      ← mul_apply_eq_comp (bosonAnnihil ^ k), ← mul_apply_eq_comp (bosonAnnihil ^ k), ← pow_succ]

/-- Bra-ket identity $\langle z \mid a^\dag \Psi \rangle = \overline{z}\, \langle z \mid \Psi
\rangle$. -/
theorem inner_coherentState_bosonCreate (z : ℂ) (Ψ : smoothFockSubmodule) :
    ⟪coherentState z, (bosonCreate Ψ : SymFock ℂ)⟫_ℂ =
      conj z * ⟪coherentState z, (Ψ : SymFock ℂ)⟫_ℂ := by
  rw [← coe_smoothCoherentState z, ← inner_bosonAnnihil_eq_inner_bosonCreate,
    bosonAnnihil_smoothCoherentState, Submodule.coe_smul, inner_smul_left]

/-- Normalization $\langle z \mid z \rangle = 1$ of coherent states. -/
theorem inner_coherentState_self (z : ℂ) :
    ⟪coherentState z, coherentState z⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_coherentState]; norm_num

/-- Coherent-state expectation of normal-ordered powers:
$\langle z \mid (a^\dag)^k a^k \mid z \rangle = |z|^{2k}$. -/
@[grind =] theorem inner_coherentState_bosonCreate_pow_mul_bosonAnnihil_pow (k : ℕ) (z : ℂ) :
    ⟪coherentState z,
        ((bosonCreate ^ k * bosonAnnihil ^ k) (smoothCoherentState z) : SymFock ℂ)⟫_ℂ =
      ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k := by
  rw [← coe_smoothCoherentState z, inner_bosonCreate_pow_mul_bosonAnnihil_pow,
    bosonAnnihil_pow_smoothCoherentState, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    coe_smoothCoherentState, inner_coherentState_self, mul_one, map_pow, ← mul_pow]
  congr 1
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-- Number-state expansion of exponential vectors:
$\varepsilon(z) = \sum_{n=0}^{\infty} \frac{z^n}{\sqrt{n!}}\, |n\rangle$ in `SymFock ℂ`. -/
theorem hasSum_expVec_numberState (z : ℂ) :
    HasSum (fun n : ℕ ↦ (z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • numberState n)
      (expVec z) := by
  have hs := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) (expVec z)
  refine hs.congr_fun fun n ↦ ?_
  change _ = sectorIncl n (expVec z n)
  have hz : symPow n z = (z ^ n) • symPow n (1 : ℂ) := by
    simpa [smul_eq_mul, mul_one] using symPow_smul n z (1 : ℂ)
  rw [expVec_apply, numberState_def, ← map_smul, hz, smul_smul, mul_comm, div_eq_mul_inv,
    Complex.ofReal_inv]

/-- Number-state `HasSum` expansion of normalized coherent states:
$|z\rangle = e^{-|z|^2 / 2} \sum_{n=0}^{\infty} \frac{z^n}{\sqrt{n!}}\, |n\rangle$ in
`SymFock ℂ`. -/
theorem hasSum_coherentState_numberState (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) •
          ((z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • numberState n))
      (coherentState z) := by
  rw [coherentState_def]
  exact (hasSum_expVec_numberState z).const_smul _

/-- `tsum` form of the number-state expansion of `coherentState z`. -/
theorem coherentState_eq_tsum_numberState (z : ℂ) :
    coherentState z =
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) •
        ∑' n : ℕ, (z ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ)) • numberState n := by
  rw [coherentState_def, (hasSum_expVec_numberState z).tsum_eq]

end BosonCCRAndStates

/-! ### 3. Boson Normal Ordering and Degenerate Operator Pull-Through -/

section BosonNormalOrdering

/-- Classical boson normal ordering of $(a^\dag a)^n$:
$(a^\dag a)^n = \sum_{l=0}^{n} S_2(n, l) (a^\dag)^l a^l$ in `Module.End ℂ smoothFockSubmodule`. -/
theorem bosonNumber_pow_eq_sum_stirlingSecond (n : ℕ) :
    (bosonCreate * bosonAnnihil) ^ n =
      ∑ l ∈ Finset.range (n + 1),
        (n.stirlingSecond l : ℂ) • (bosonCreate ^ l * bosonAnnihil ^ l) := by
  have hg := (isWeylPair_listProd_genDegNormalOrder isWeylPair_bosonCreate_bosonAnnihil
    (0 : ℂ) (r := 1) (s := 1) le_rfl n).2
  have hmap : ((List.range n).map fun k : ℕ ↦
      bosonCreate ^ 1 * bosonAnnihil ^ 1 -
        algebraMap ℂ (Module.End ℂ smoothFockSubmodule) ((k : ℂ) * 0) * bosonCreate ^ (1 - 1)) =
      List.replicate n (bosonCreate * bosonAnnihil) :=
    List.ext_get (by simp) fun i _ _ ↦ by simp
  rw [hmap, List.prod_replicate, Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, mul_one] at hg
  rw [hg]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [genDegStirlingSecond_one_one_eq, degenerateStirlingSecond_zero_left, ← Algebra.smul_def]

/-- Degenerate boson normal ordering of $(a^\dag a)_{n, \lambda}$ in
`Module.End ℂ smoothFockSubmodule`:
$\prod_{k=0}^{n-1} (a^\dag a - k\lambda) = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (a^\dag)^k a^k$.
-/
theorem bosonNumber_degDescFactorial_eq_sum (lam : ℂ) (n : ℕ) :
    ((List.range n).map fun k : ℕ ↦
        bosonCreate * bosonAnnihil -
          ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k • (bosonCreate ^ k * bosonAnnihil ^ k) := by
  have hg := (isWeylPair_listProd_genDegNormalOrder isWeylPair_bosonCreate_bosonAnnihil
    lam (r := 1) (s := 1) le_rfl n).2
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one,
    ← Algebra.smul_def, genDegStirlingSecond_one_one_eq] at hg
  exact hg

/-- Classical generalized $(r, s)$-boson normal ordering in `Module.End ℂ smoothFockSubmodule`
for $1 \le n$ and $s \le r$:
$((a^\dag)^r a^s)^n = (a^\dag)^{n(r-s)} \sum_{k=s}^{ns} S_{r, s}(n, k) (a^\dag)^k a^k$. -/
theorem boson_pow_normal_ordering {r s n : ℕ} (hn : 1 ≤ n) (hsr : s ≤ r) :
    (bosonCreate ^ r * bosonAnnihil ^ s) ^ n =
      bosonCreate ^ (n * (r - s)) *
        ∑ k ∈ Finset.Icc s (n * s),
          (genStirlingSecond r s n k : ℂ) • (bosonCreate ^ k * bosonAnnihil ^ k) := by
  simpa only [Algebra.smul_def, map_natCast] using
    isWeylPair_pow_normalOrder isWeylPair_bosonCreate_bosonAnnihil hn hsr

/-- Generalized degenerate $(r, s)$-boson normal ordering in `Module.End ℂ smoothFockSubmodule`
for $s \le r$:
$\prod_{k=0}^{n-1} \bigl((a^\dag)^{r-s} ((a^\dag)^s a^s - k\lambda)\bigr)
= \prod_{k=0}^{n-1} \bigl((a^\dag)^r a^s - k\lambda (a^\dag)^{r-s}\bigr)
= (a^\dag)^{n(r-s)} \sum_{k=0}^{ns} S_\lambda^{(r, s)}(n, k) (a^\dag)^k a^k$. -/
theorem boson_genDegNormalOrder (lam : ℂ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    (((List.range n).map fun k : ℕ ↦
        bosonCreate ^ (r - s) * (bosonCreate ^ s * bosonAnnihil ^ s -
          ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule))).prod =
      ((List.range n).map fun k : ℕ ↦
        bosonCreate ^ r * bosonAnnihil ^ s - ((k : ℂ) * lam) • bosonCreate ^ (r - s)).prod) ∧
    (((List.range n).map fun k : ℕ ↦
        bosonCreate ^ r * bosonAnnihil ^ s - ((k : ℂ) * lam) • bosonCreate ^ (r - s)).prod =
      bosonCreate ^ (n * (r - s)) * ∑ k ∈ Finset.range (n * s + 1),
        genDegStirlingSecond lam r s n k • (bosonCreate ^ k * bosonAnnihil ^ k)) := by
  simpa only [Algebra.smul_def, mul_one] using
    isWeylPair_listProd_genDegNormalOrder isWeylPair_bosonCreate_bosonAnnihil lam hsr n

/-- Source-typo witness: replacing the upper summation bound $ns$ by $rs$ fails when $n > r$ under
all standing assumptions ($\lambda \in \mathbb{R}$, $1 \le s \le r$, $1 \le n$), for instance at
$(r, s, n, \lambda, z) = (1, 1, 2, 0, 1)$. -/
theorem eq_34_upper_bound_rs_counterexample :
    ∃ (r s n : ℕ) (lam : ℝ) (z : ℂ), 1 ≤ s ∧ s ≤ r ∧ 1 ≤ n ∧ z ≠ 0 ∧
      ⟪coherentState z,
        ((((List.range n).map fun k : ℕ ↦
            bosonCreate ^ r * bosonAnnihil ^ s -
              ((k : ℂ) * (lam : ℂ)) • bosonCreate ^ (r - s)).prod)
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ ≠
      ⟪coherentState z,
        ((bosonCreate ^ (n * (r - s)) * ∑ k ∈ Finset.range (r * s + 1),
            genDegStirlingSecond (lam : ℂ) r s n k • (bosonCreate ^ k * bosonAnnihil ^ k))
          (smoothCoherentState z) : SymFock ℂ)⟫_ℂ := by
  refine ⟨1, 1, 2, 0, 1, le_rfl, le_rfl, by decide, one_ne_zero, ?_⟩
  simp only [Complex.ofReal_zero]
  have hL : ⟪coherentState (1 : ℂ),
      ((((List.range 2).map fun k : ℕ ↦
          bosonCreate ^ 1 * bosonAnnihil ^ 1 -
            ((k : ℂ) * 0) • bosonCreate ^ (1 - 1)).prod)
        (smoothCoherentState 1) : SymFock ℂ)⟫_ℂ = 2 := by
    rw [(boson_genDegNormalOrder (0 : ℂ) (r := 1) (s := 1) le_rfl 2).2]
    simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, LinearMap.sum_apply,
      LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right,
      inner_coherentState_bosonCreate_pow_mul_bosonAnnihil_pow, norm_one, one_pow,
      genDegStirlingSecond_one_one_eq, degenerateStirlingSecond_zero_left]
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond]
  have hR : ⟪coherentState (1 : ℂ),
      ((bosonCreate ^ (2 * (1 - 1)) * ∑ k ∈ Finset.range (1 * 1 + 1),
          genDegStirlingSecond (0 : ℂ) 1 1 2 k • (bosonCreate ^ k * bosonAnnihil ^ k))
        (smoothCoherentState 1) : SymFock ℂ)⟫_ℂ = 1 := by
    simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, LinearMap.sum_apply,
      LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right,
      inner_coherentState_bosonCreate_pow_mul_bosonAnnihil_pow, norm_one, one_pow,
      genDegStirlingSecond_one_one_eq, degenerateStirlingSecond_zero_left]
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond]
  rw [hL, hR]; norm_num

/-- Shifted degenerate number-operator normal ordering in `Module.End ℂ smoothFockSubmodule`:
$\prod_{k=0}^{n-1} (a^\dag a + r - k\lambda)
= \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} (a^\dag)^k a^k$. -/
theorem bosonNumber_add_degDescFactorial_eq_sum (lam : ℂ) (r n : ℕ) :
    ((List.range n).map fun k : ℕ ↦
        bosonCreate * bosonAnnihil + (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) -
          ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond lam r n k • (bosonCreate ^ k * bosonAnnihil ^ k) := by
  have hg := isWeylPair_euler_add_degDescFactorial_eq_sum isWeylPair_bosonCreate_bosonAnnihil
    lam r n
  have hr : ((r : ℕ) : Module.End ℂ smoothFockSubmodule) =
      (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hg
  rwa [← hr]

/-- Degenerate falling-factorial operator $\prod_{k=0}^{n-1} (A - k\lambda I)$ in
`Module.End ℂ smoothFockSubmodule`. -/
def degFactOp (A : Module.End ℂ smoothFockSubmodule) (lam : ℂ) (n : ℕ) :
    Module.End ℂ smoothFockSubmodule :=
  ((List.range n).map fun k : ℕ ↦ A - ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod

/-- Unfolding identity for `degFactOp`. -/
theorem degFactOp_def (A : Module.End ℂ smoothFockSubmodule) (lam : ℂ) (n : ℕ) :
    degFactOp A lam n =
      ((List.range n).map fun k : ℕ ↦
        A - ((k : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)).prod := rfl

@[simp] theorem degFactOp_zero (A : Module.End ℂ smoothFockSubmodule) (lam : ℂ) :
    degFactOp A lam 0 = 1 := by simp [degFactOp_def]

/-- Right-multiplicative recurrence for `degFactOp`. -/
theorem degFactOp_succ (A : Module.End ℂ smoothFockSubmodule) (lam : ℂ) (n : ℕ) :
    degFactOp A lam (n + 1) =
      degFactOp A lam n * (A - ((n : ℂ) * lam) • (1 : Module.End ℂ smoothFockSubmodule)) := by
  simp [degFactOp_def, List.range_succ]

/-- Polynomial evaluation representation
`degFactOp A lam n = Polynomial.aeval A (degenerateDescPochhammer ℂ lam n)`. -/
theorem degFactOp_eq_aeval (A : Module.End ℂ smoothFockSubmodule) (lam : ℂ) (n : ℕ) :
    degFactOp A lam n = Polynomial.aeval A (degenerateDescPochhammer ℂ lam n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFactOp_succ, ih, degenerateDescPochhammer_succ, map_mul, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

private lemma mul_aeval_eq_aeval_mul {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (c A B : S) (h : c * A = B * c) (p : R[X]) :
    c * Polynomial.aeval A p = Polynomial.aeval B p * c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, mul_smul_comm]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc, ← pow_succ']

private lemma aeval_comp_X_add_C {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (A : S) (s : R) (p : R[X]) :
    Polynomial.aeval A (p.comp (Polynomial.X + Polynomial.C s)) =
      Polynomial.aeval (A + algebraMap R S s) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, map_add, hp, hq]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, map_mul, Polynomial.aeval_C, map_pow, map_add,
      Polynomial.aeval_X, Polynomial.aeval_C, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]

/-- Commutation of `bosonAnnihil` across `Polynomial.aeval (bosonCreate * bosonAnnihil + r)`. -/
theorem bosonAnnihil_mul_aeval (r : ℂ) (p : ℂ[X]) :
    bosonAnnihil * Polynomial.aeval (bosonCreate * bosonAnnihil + r • 1) p =
      Polynomial.aeval (bosonAnnihil * bosonCreate + r • 1) p * bosonAnnihil := by
  refine mul_aeval_eq_aeval_mul bosonAnnihil _ _ ?_ p
  rw [mul_add, add_mul, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- Pull-through identity for `bosonAnnihil` across `degFactOp`:
$a\, (a^\dag a + r)_{k, \lambda} = (a a^\dag + r)_{k, \lambda}\, a
= (a^\dag a + r + 1)_{k, \lambda}\, a$. -/
theorem bosonAnnihil_mul_degFactOp (lam : ℂ) (r k : ℕ) :
    bosonAnnihil * degFactOp (bosonCreate * bosonAnnihil + (r : ℂ) • 1) lam k =
      degFactOp (bosonCreate * bosonAnnihil + ((r + 1 : ℕ) : ℂ) • 1) lam k * bosonAnnihil := by
  rw [degFactOp_eq_aeval, bosonAnnihil_mul_aeval, ← degFactOp_eq_aeval]
  have h1 := eq_add_of_sub_eq' bosonAnnihil_mul_bosonCreate_sub
  have hadd : (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) + 1 =
      ((r + 1 : ℕ) : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  rw [h1, add_assoc, add_comm (1 : Module.End ℂ smoothFockSubmodule), ← add_assoc,
    add_assoc (bosonCreate * bosonAnnihil), hadd]

/-- Quadratic pull-through identity for $a^\dag a$:
$(a^\dag a)\, (a^\dag a + r)_{k, \lambda} =
a^\dag\, (a^\dag a + r + 1)_{k, \lambda}\, a$. -/
theorem bosonNumber_mul_degFactOp (lam : ℂ) (r k : ℕ) :
    (bosonCreate * bosonAnnihil) * degFactOp (bosonCreate * bosonAnnihil + (r : ℂ) • 1) lam k =
      bosonCreate * degFactOp (bosonCreate * bosonAnnihil + ((r + 1 : ℕ) : ℂ) • 1) lam k *
        bosonAnnihil := by
  rw [mul_assoc, bosonAnnihil_mul_degFactOp, ← mul_assoc]

/-- Left-peel identity `(x)_{n+1, \lambda} = x (x - \lambda)_{n, \lambda}` for `degFactOp`. -/
theorem degFactOp_succ' (A : Module.End ℂ smoothFockSubmodule) (lam : ℂ) (n : ℕ) :
    degFactOp A lam (n + 1) = A * degFactOp (A - lam • 1) lam n := by
  rw [degFactOp_eq_aeval, degFactOp_eq_aeval]
  have hpoly : degenerateDescPochhammer ℂ lam (n + 1) =
      Polynomial.X *
        (degenerateDescPochhammer ℂ lam n).comp (Polynomial.X + Polynomial.C (-lam)) := by
    refine Polynomial.funext fun x ↦ ?_
    simp [degenerateDescFactorial_succ', sub_eq_add_neg]
  rw [hpoly, map_mul, Polynomial.aeval_X, aeval_comp_X_add_C, Algebra.algebraMap_eq_smul_one,
    neg_smul, ← sub_eq_add_neg]

/-- Chu--Vandermonde shift expansion for `degFactOp (A - lam • 1)`:
$(A - \lambda)_{n, \lambda} = \sum_{k=0}^{n} \binom{n}{k} (-\lambda)_{n - k, \lambda}
(A)_{k, \lambda}$. -/
theorem degFactOp_sub_lam_eq_sum (A : Module.End ℂ smoothFockSubmodule) (lam : ℂ) (n : ℕ) :
    degFactOp (A - lam • 1) lam n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * degenerateDescFactorial lam (-lam) (n - k)) • degFactOp A lam k := by
  rw [degFactOp_eq_aeval]
  have hpoly : degenerateDescPochhammer ℂ lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℂ) * degenerateDescFactorial lam (-lam) (n - k)) *
          (degenerateDescPochhammer ℂ lam k).comp (Polynomial.X + Polynomial.C lam) := by
    refine Polynomial.funext fun x ↦ ?_
    simp only [eval_degenerateDescPochhammer, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    have hadd := degenerateDescFactorial_add lam (x + lam) (-lam) n
    rw [add_neg_cancel_right] at hadd
    rw [hadd]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, aeval_comp_X_add_C]
  simp only [Algebra.algebraMap_eq_smul_one, sub_add_cancel]
  rw [← degFactOp_eq_aeval, smul_mul_assoc, one_mul]

/-- Sector-wise action of `(bosonCreate ^ r * bosonAnnihil ^ r)` on `smoothFockSubmodule`:
`((bosonCreate ^ r * bosonAnnihil ^ r) Ψ : SymFock ℂ) m = (m.descFactorial r : ℂ) • Ψ m`. -/
theorem coe_bosonCreate_pow_mul_bosonAnnihil_pow_apply (r : ℕ) (Ψ : smoothFockSubmodule)
    (m : ℕ) :
    ((bosonCreate ^ r * bosonAnnihil ^ r) Ψ : SymFock ℂ) m =
      (m.descFactorial r : ℂ) • (Ψ : SymFock ℂ) m := by
  induction r generalizing Ψ with
  | zero => simp
  | succ r ih =>
    have hop : bosonCreate ^ (r + 1) * bosonAnnihil ^ (r + 1) =
        (bosonCreate ^ r * bosonAnnihil ^ r) *
          (bosonNumber - (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule)) := by
      have hpe := isWeylPair_bosonCreate_bosonAnnihil.euler_mul_d_pow () r
      have hr : ((r : ℕ) : Module.End ℂ smoothFockSubmodule) =
          (r : ℂ) • (1 : Module.End ℂ smoothFockSubmodule) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc bosonCreate, hpe, ← mul_assoc,
        ← bosonNumber_eq_bosonCreate_mul_bosonAnnihil, hr]
    rw [hop, mul_apply_eq_comp, ih, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Submodule.coe_sub, Submodule.coe_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, coe_bosonNumber_sector, ← sub_smul, smul_smul]
    by_cases hm : r ≤ m
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hm]; congr 1; ring
    · push Not at hm
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
        Nat.cast_zero, zero_mul, zero_smul]

/-- Sector-wise action of `degFactOp (bosonCreate ^ r * bosonAnnihil ^ r) lam k` on
`smoothFockSubmodule`: multiplies sector `m` by
`degenerateDescFactorial lam (m.descFactorial r : ℂ) k`. -/
theorem coe_degFactOp_bosonCreate_pow_mul_bosonAnnihil_pow_apply (lam : ℂ) (r k : ℕ)
    (Ψ : smoothFockSubmodule) (m : ℕ) :
    (degFactOp (bosonCreate ^ r * bosonAnnihil ^ r) lam k Ψ : SymFock ℂ) m =
      degenerateDescFactorial lam (m.descFactorial r : ℂ) k • (Ψ : SymFock ℂ) m := by
  induction k generalizing Ψ with
  | zero => simp
  | succ k ih =>
    rw [degFactOp_succ, mul_apply_eq_comp, ih, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, coe_bosonCreate_pow_mul_bosonAnnihil_pow_apply,
      degenerateDescFactorial_succ, ← sub_smul, smul_smul]

end BosonNormalOrdering

/-! ### 4. Classical Coherent-State Expectation and Generating Series -/

section ClassicalCoherentGenerating

private lemma inv_factorial_eq_ratCast (n : ℕ) :
    algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) = (n.factorial : ℂ)⁻¹ := by
  rw [one_div, map_inv₀, map_natCast]

/-- Coherent-state expectation of the degenerate number factorial:
$\langle z \mid (a^\dag a)_{n, \lambda} \mid z \rangle = \phi_{n, \lambda}(|z|^2)$. -/
theorem inner_coherentState_bosonNumber_degDescFactorial (lam z : ℂ) (n : ℕ) :
    ⟪coherentState z,
        (((List.range n).map fun k : ℕ ↦
            bosonCreate * bosonAnnihil - ((k : ℂ) * lam) •
              (1 : Module.End ℂ smoothFockSubmodule)).prod (smoothCoherentState z) :
          SymFock ℂ)⟫_ℂ =
      degenerateBellPoly lam ((‖z‖ ^ 2 : ℝ) : ℂ) n := by
  rw [bosonNumber_degDescFactorial_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    inner_sum, inner_smul_right, inner_coherentState_bosonCreate_pow_mul_bosonAnnihil_pow,
    degenerateBellPoly_def]

/-- Formal exponential generating series in $\mathbb{C}\llbracket X \rrbracket$:
$\sum_{n=0}^{\infty} \langle z \mid (a^\dag a)_{n, \lambda} \mid z \rangle \frac{X^n}{n!}
= \exp\bigl(|z|^2 (e_\lambda(X) - 1)\bigr)$. -/
theorem coherentState_bosonNumber_degExp_powerSeries (lam z : ℂ) :
    PowerSeries.mk (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ *
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil - ((k : ℂ) * lam) •
                (1 : Module.End ℂ smoothFockSubmodule)).prod (smoothCoherentState z) :
            SymFock ℂ)⟫_ℂ) =
      (PowerSeries.exp ℂ).subst
        (PowerSeries.C ((‖z‖ ^ 2 : ℝ) : ℂ) * (PowerSeries.degExp lam 1 - 1)) := by
  rw [PowerSeries.exp_C_mul_degExp_sub_one]
  ext n
  simp only [PowerSeries.coeff_mk, inner_coherentState_bosonNumber_degDescFactorial,
    inv_factorial_eq_ratCast]

/-- Convergent real-analytic coherent-state exponential generating series for $|\lambda t| < 1$:
$\sum_{n=0}^{\infty} \langle z \mid (a^\dag a)_{n, \lambda} \mid z \rangle \frac{t^n}{n!}
= \exp\bigl(|z|^2 (e_\lambda(t) - 1)\bigr)$. -/
theorem hasSum_coherentState_bosonNumber_degExp {lam : ℝ} (z : ℂ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil - ((k : ℂ) * (lam : ℂ)) •
                (1 : Module.End ℂ smoothFockSubmodule)).prod (smoothCoherentState z) :
            SymFock ℂ)⟫_ℂ * ((t : ℂ) ^ n / (n.factorial : ℂ)))
      (Complex.exp (((‖z‖ ^ 2 : ℝ) : ℂ) * ((Real.degenerateExp lam 1 t : ℂ) - 1))) := by
  have hc := Complex.ofRealCLM.hasSum (Real.hasSum_degenerateBellPoly (lam := lam) (‖z‖ ^ 2) ht)
  rw [Complex.ofRealCLM_apply, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [Complex.ofRealCLM_apply, inner_coherentState_bosonNumber_degDescFactorial]
  have hmap := RingHom.map_degenerateBellPoly Complex.ofRealHom lam (‖z‖ ^ 2) n
  have hpoly : ((degenerateBellPoly lam (‖z‖ ^ 2) n : ℝ) : ℂ) =
      degenerateBellPoly (lam : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) n := by simpa using hmap
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    at hpoly ⊢
  rw [hpoly]

/-- `tsum` form of the convergent coherent-state exponential generating series for
$|\lambda t| < 1$. -/
theorem tsum_coherentState_bosonNumber_degExp {lam : ℝ} (z : ℂ) {t : ℝ} (ht : |lam * t| < 1) :
    ∑' n : ℕ,
        ⟪coherentState z,
          (((List.range n).map fun k : ℕ ↦
              bosonCreate * bosonAnnihil - ((k : ℂ) * (lam : ℂ)) •
                (1 : Module.End ℂ smoothFockSubmodule)).prod (smoothCoherentState z) :
            SymFock ℂ)⟫_ℂ * ((t : ℂ) ^ n / (n.factorial : ℂ)) =
      Complex.exp (((‖z‖ ^ 2 : ℝ) : ℂ) * ((Real.degenerateExp lam 1 t : ℂ) - 1)) :=
  (hasSum_coherentState_bosonNumber_degExp z ht).tsum_eq

end ClassicalCoherentGenerating

end Papers.arxiv_2305_04302

end
