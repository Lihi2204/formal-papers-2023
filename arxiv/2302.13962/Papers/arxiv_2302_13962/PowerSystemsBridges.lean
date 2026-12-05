module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v1, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13962.GeneralApproximation
public import Papers.arxiv_2302_13962.PowerSystemsEquiv

/-!
# Section 2 Bridges, Assumption 1, and Tri-Level Values for Power Systems

Bridges between Section 3 concrete power-system matrices (`powerA'`, `poweraDG`, `powerb`, `powerc`)
and the general Section 2 weakly connected mixed-integer robust optimization framework
(`weaklyConnectedSet`, `SatisfiesHAndBetaBounds`, `IsSingleLevelMcCormickLPFeasible`,
`IsSingleLevelMIPFeasible`), together with Assumption 1 predicates, root-bus recession rays, and
tri-level robust optimization value definitions.

## Main declarations

- **Section 2 bridge**: `powerSec2ColEquiv`, `powerSec2Y`, `powerSec2A'`, `powerSec2b'`,
  `powerSec2B`, `powerSec2Bx`, `powerSec2Bh`, `powerSec2b0`, `powerSec2c`,
  `mem_powerSystemAmbiguitySet_iff_ambiguityPolytope_one`,
  `powerSystemAmbiguitySet_nonneg_of_rep`, `powerSystemAmbiguitySet_nonneg`,
  `mem_weaklyConnectedSet_powerSec2_iff`, `mem_weaklyConnectedFixedSlice_powerSec2_iff`
- **Assumption 1 & single-level bridges**: `SatisfiesPowerLPAssumption1`,
  `SatisfiesPowerMIPAssumption1`, `satisfiesHAndBetaBounds_of_powerLPAssumption1`,
  `satisfiesHAndBetaBounds_of_powerMIPAssumption1`,
  `isSingleLevelMcCormickLPFeasible_of_powerSingleLevelLPFeasible`,
  `isSingleLevelMIPFeasible_of_powerSingleLevelMIPFeasible`,
  `singleLevelMcCormickObj_eq_powerSingleLevelObj`
- **Root-bus recession rays**: `powerRootBusRecessionRay`,
  `powerc_dotProduct_powerRootBusRecessionRay`, `powerRootBus_recessionRay`,
  `powerRootBus_recessionRay_fixedBinary`
- **Tri-level values**: `triLevelPowerLPWorstCaseValue`, `triLevelPowerWorstCaseValue`,
  `triLevelPowerLPRobustOptValue`, `triLevelPowerRobustOptValue`,
  `triLevelPowerWorstCaseValue_eq_sec2`
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

section Section2Bridge
variable {B L N_G N_DG N_S : Type*} {nT : ℕ}

/-- Column permutation reordering `(PowerContVar ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar` to
`PowerY' ⊕ (N_DG × Fin nT)`. -/
@[expose] def powerSec2ColEquiv (N_G N_DG N_S L B : Type*) (nT : ℕ) :
    (PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar N_S nT ≃
      PowerY' N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT) where
  toFun
    | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl v)
    | Sum.inl (Sum.inr it) => Sum.inr it
    | Sum.inr b => Sum.inl (Sum.inr b)
  invFun
    | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl v)
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr it => Sum.inl (Sum.inr it)
  left_inv x := by rcases x with (_ | _) | _ <;> rfl
  right_inv x := by rcases x with (_ | _) | _ <;> rfl

/-- Section 2 third-level decision vector obtained from `(y', Pdg)`. -/
@[expose] def powerSec2Y (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ) :
    ((PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar N_S nT) → ℝ :=
  Sum.elim y' Pdg ∘ powerSec2ColEquiv N_G N_DG N_S L B nT

/-- Section 2 matrix $A'$ matching `powerA'` and `poweraDG`. -/
@[expose] noncomputable def powerSec2A' [DecidableEq B] [DecidableEq L] [DecidableEq N_G]
    [DecidableEq N_DG] [DecidableEq N_S] (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B)
    (storageBus : N_S → B) (src dst : L → B) (reactance : L → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ) :
    Matrix (PowerRow B L N_G N_DG N_S nT)
      ((PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar N_S nT) ℝ :=
  (Matrix.fromCols
    (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
    (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)).submatrix id
    (powerSec2ColEquiv N_G N_DG N_S L B nT)

/-- Section 2 right-hand side $b'$ at $(P_G, P_{fl})$. -/
@[expose] def powerSec2b' [DecidableEq B] (rootBus : B) (Pd : B → Fin nT → ℝ)
    (PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ) (Pforecast PdgMin : N_DG → Fin nT → ℝ)
    (sMax : L → ℝ) (socMin socMax : N_S → Fin nT → ℝ) (socInit : N_S → ℝ)
    (PG : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ) : PowerRow B L N_G N_DG N_S nT → ℝ :=
  powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax socInit
    PG Pfl

/-- Section 2 matrix $B$ picking out $-P_{DG}$ for $P_{DG} \leq P_{DG,\max}$. -/
@[expose] def powerSec2B [DecidableEq N_DG] : Matrix (N_DG × Fin nT)
    ((PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar N_S nT) ℝ :=
  (Matrix.fromCols (0 : Matrix (N_DG × Fin nT) (PowerY' N_G N_DG N_S L B nT) ℝ)
    (-(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ))).submatrix id
    (powerSec2ColEquiv N_G N_DG N_S L B nT)

/-- Section 2 coupling matrix $B_x = 0$ on the $P_{DG} \leq P_{DG,\max}$ block. -/
@[expose] def powerSec2Bx : Matrix (N_DG × Fin nT) ((N_G × Fin nT) ⊕ Fin nT) ℝ := 0

/-- Section 2 uncertainty coefficient matrix $B_h = -I$. -/
@[expose] def powerSec2Bh [DecidableEq N_DG] : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ :=
  -(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ)

/-- Section 2 constant offset $b_0 = 0$ on the $P_{DG} \leq P_{DG,\max}$ block. -/
@[expose] def powerSec2b0 : (N_DG × Fin nT) → ℝ := 0

/-- Section 2 objective vector $c$ corresponding to `powerc`. -/
@[expose] def powerSec2c (rPlus rMinus : N_G → Fin nT → ℝ) (psl : Fin nT → ℝ)
    (fPlus fMinus : N_DG → ℝ) :
    ((PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar N_S nT) → ℝ :=
  Sum.elim (powerc rPlus rMinus psl fPlus fMinus) 0 ∘ powerSec2ColEquiv N_G N_DG N_S L B nT

/-- Exact polytope characterization of `powerSystemAmbiguitySet` with `BΩ = 1`. -/
theorem mem_powerSystemAmbiguitySet_iff_ambiguityPolytope_one {T : Type*}
    [Fintype N_DG] [Fintype T] [DecidableEq N_DG] [DecidableEq T]
    (Pplus Pforecast : N_DG → T → ℝ) (R : ℝ) (PdgMax : N_DG → T → ℝ) :
    PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      Function.uncurry PdgMax ∈ ambiguityPolytope (powerAmbiguityAΩ (N_DG := N_DG) (T := T))
        (1 : Matrix ((N_DG × T) ⊕ (N_DG × T) ⊕ T) ((N_DG × T) ⊕ (N_DG × T) ⊕ T) ℝ)
        (powerAmbiguitybΩ Pplus Pforecast R) :=
  mem_powerSystemAmbiguitySet_iff_ambiguityPolytope Pplus Pforecast R PdgMax

/-- Every realization in a polytope representation of `powerSystemAmbiguitySet` is
componentwise nonnegative. -/
theorem powerSystemAmbiguitySet_nonneg_of_rep {T kΩ ιEta : Type*}
    [Fintype N_DG] [Fintype T] [Fintype ιEta]
    {Pplus Pforecast : N_DG → T → ℝ} {R : ℝ}
    {AΩ : Matrix (N_DG × T) kΩ ℝ} {BΩ : Matrix ιEta kΩ ℝ} {bΩ : kΩ → ℝ}
    (hΩ_rep : ∀ PdgMax : N_DG → T → ℝ, PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      Function.uncurry PdgMax ∈ ambiguityPolytope AΩ BΩ bΩ) :
    ∀ h ∈ ambiguityPolytope AΩ BΩ bΩ, ∀ it : N_DG × T, 0 ≤ h it := by
  intro h hh it
  have hFun : Function.uncurry (Function.curry h) = h := funext fun ⟨_, _⟩ ↦ rfl
  have hMem := (hΩ_rep (Function.curry h)).mpr (by rw [hFun]; exact hh)
  exact ((isPowerSystemAmbiguityMember_iff.mp
    (mem_powerSystemAmbiguitySet_iff.mp hMem)).1 it.1 it.2).1

/-- Every realization in the concrete power-system ambiguity polytope is componentwise
nonnegative. -/
theorem powerSystemAmbiguitySet_nonneg {T : Type*}
    [Fintype N_DG] [Fintype T] [DecidableEq N_DG] [DecidableEq T]
    (Pplus Pforecast : N_DG → T → ℝ) (R : ℝ) :
    ∀ h ∈ ambiguityPolytope (powerAmbiguityAΩ (N_DG := N_DG) (T := T))
      (powerAmbiguityBΩ (N_DG := N_DG) (T := T)) (powerAmbiguitybΩ Pplus Pforecast R),
      ∀ it : N_DG × T, 0 ≤ h it :=
  powerSystemAmbiguitySet_nonneg_of_rep
    (mem_powerSystemAmbiguitySet_iff_ambiguityPolytope Pplus Pforecast R)

private lemma fromCols_submatrix_mulVec {m n₁ n₂ Y₂ : Type*} [Fintype n₁] [Fintype n₂] [Fintype Y₂]
    (M₁ : Matrix m n₁ ℝ) (M₂ : Matrix m n₂ ℝ) (e : Y₂ ≃ n₁ ⊕ n₂) (v₁ : n₁ → ℝ) (v₂ : n₂ → ℝ) :
    (Matrix.fromCols M₁ M₂).submatrix id e *ᵥ (Sum.elim v₁ v₂ ∘ e) = M₁ *ᵥ v₁ + M₂ *ᵥ v₂ := by
  ext r; simp only [mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply,
    Pi.add_apply]
  rw [Equiv.sum_comp e (fun x ↦ Matrix.fromCols M₁ M₂ r x * Sum.elim v₁ v₂ x), Fintype.sum_sum_type]
  simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr]

/-- Decomposition of a Section 2 decision vector `y` via `powerSec2Y`. -/
theorem powerSec2Y_eq
    (y : ((PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar N_S nT) → ℝ) :
    y = powerSec2Y ((y ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inl)
      ((y ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inr) := by
  ext col; rcases col with (_ | _) | _ <;> rfl

/-- Round-trip identity for `intraDayOfPowerY'` on `powerSec2Y y' Pdg`. -/
theorem intraDayOfPowerY'_powerSec2Y (Pfl : Fin nT → ℝ) (y' : PowerY' N_G N_DG N_S L B nT → ℝ)
    (Pdg : N_DG × Fin nT → ℝ) :
    intraDayOfPowerY' Pfl ((powerSec2Y y' Pdg ∘
      (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inl)
      ((powerSec2Y y' Pdg ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inr) =
      intraDayOfPowerY' Pfl y' Pdg := by
  have h1 : (powerSec2Y y' Pdg ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inl = y' := by
    ext (v | b) <;> rfl
  rw [h1]; rfl

private lemma powerSec2B_mulVec [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
    [DecidableEq N_DG] (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ) :
    powerSec2B *ᵥ powerSec2Y y' Pdg = -Pdg := by
  have h := fromCols_submatrix_mulVec
    (0 : Matrix (N_DG × Fin nT) (PowerY' N_G N_DG N_S L B nT) ℝ)
    (-(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ)) (powerSec2ColEquiv N_G N_DG N_S L B nT)
    y' Pdg
  simpa [powerSec2B, powerSec2Y, Matrix.zero_mulVec, zero_add, neg_mulVec] using h

private lemma thirdLevelRhs_powerSec2 [Fintype N_G] [Fintype N_DG] [DecidableEq N_DG]
    (x : ((N_G × Fin nT) ⊕ Fin nT) → ℝ) (h : N_DG × Fin nT → ℝ) :
    thirdLevelRhs powerSec2Bx powerSec2Bh powerSec2b0 x h = -h := by
  ext it; rw [thirdLevelRhs_apply]; simp [powerSec2Bx, powerSec2Bh, powerSec2b0, neg_mulVec]

/-- Dot-product preservation for `powerSec2c ⬝ᵥ powerSec2Y y' Pdg`. -/
theorem powerSec2c_dotProduct_powerSec2Y [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG]
    [Fintype N_S] (rPlus rMinus : N_G → Fin nT → ℝ) (psl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ) :
    powerSec2c rPlus rMinus psl fPlus fMinus ⬝ᵥ powerSec2Y y' Pdg =
      powerc rPlus rMinus psl fPlus fMinus ⬝ᵥ y' := by
  rw [dotProduct, powerSec2c, powerSec2Y]; dsimp only [Function.comp_apply]
  rw [Equiv.sum_comp (powerSec2ColEquiv N_G N_DG N_S L B nT)
      (fun x ↦ Sum.elim (powerc rPlus rMinus psl fPlus fMinus) 0 x * Sum.elim y' Pdg x),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

section WeaklyConnectedEquiv
variable [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
variable [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG] [DecidableEq N_S]
variable {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
variable {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
variable {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
variable {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
variable {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
variable {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}

/-- Membership in Section 2's `weaklyConnectedSet` matches `IntraDaySchedule.Feasible`. -/
theorem mem_weaklyConnectedSet_powerSec2_iff
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (x : ((N_G × Fin nT) ⊕ Fin nT) → ℝ)
    (y : ((PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar N_S nT) → ℝ) :
    y ∈ weaklyConnectedSet (powerSec2A' rootBus genBus dgBus storageBus src dst reactance E ΔT
          PchMin PchMax PdchMin PdchMax) (powerSec2b' rootBus Pd PGmin PGmax PGplusMax PGminusMin
          Pforecast PdgMin sMax socMin socMax socInit PG Pfl)
        powerSec2B powerSec2Bx powerSec2Bh powerSec2b0 x (Function.uncurry PdgMax) ↔
      (intraDayOfPowerY' Pfl ((y ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inl)
          ((y ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inr)).Feasible
        rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax PGplusMax
        PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin PchMax
        PdchMin PdchMax := by
  let y' := (y ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inl
  let Pdg := (y ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inr
  have hY : y = powerSec2Y y' Pdg := powerSec2Y_eq y
  conv_lhs => rw [hY]
  rw [mem_weaklyConnectedSet_iff, isWeaklyConnectedThirdLevel_iff,
    ← isPowerThirdLevelPrimalFeasible_power_and_binary_iff hReact hE,
    isPowerThirdLevelPrimalFeasible_iff]
  have hA := fromCols_submatrix_mulVec (powerA' rootBus genBus storageBus src dst reactance E ΔT
    PchMin PchMax PdchMin PdchMax) (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
    (powerSec2ColEquiv N_G N_DG N_S L B nT) y' Pdg
  change powerSec2A' rootBus genBus dgBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin
    PdchMax *ᵥ powerSec2Y y' Pdg = _ at hA
  simp only [hA, powerSec2B_mulVec, thirdLevelRhs_powerSec2, powerSec2b', Pi.neg_apply,
    neg_le_neg_iff]
  have hBinEq : IsBinaryVec (powerSec2Y y' Pdg ∘ Sum.inr) ↔
      ∀ st : N_S × Fin nT, IsBinary (y' (powerProjμch st)) ∧ IsBinary (y' (powerProjμdch st)) := by
    rw [isBinaryVec_iff]
    refine ⟨fun h st ↦ ⟨by simpa [powerSec2Y, powerSec2ColEquiv,
      powerProjμch_apply] using h (.inl st),
      by simpa [powerSec2Y, powerSec2ColEquiv, powerProjμdch_apply] using h (.inr st)⟩,
      fun h ↦ ?_⟩
    rintro (st | st)
    · simpa [powerSec2Y, powerSec2ColEquiv, powerProjμch_apply] using (h st).1
    · simpa [powerSec2Y, powerSec2ColEquiv, powerProjμdch_apply] using (h st).2
  rw [hBinEq]; tauto

/-- Membership in Section 2's fixed-binary slice matches fixed-binary
`IntraDaySchedule.Feasible`. -/
theorem mem_weaklyConnectedFixedSlice_powerSec2_iff
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (x : ((N_G × Fin nT) ⊕ Fin nT) → ℝ) (μStar : PowerBinVar N_S nT → ℝ)
    (y : ((PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) ⊕ PowerBinVar N_S nT) → ℝ) :
    y ∈ weaklyConnectedFixedSlice (powerSec2A' rootBus genBus dgBus storageBus src dst reactance
          E ΔT PchMin PchMax PdchMin PdchMax) (powerSec2b' rootBus Pd PGmin PGmax PGplusMax
          PGminusMin Pforecast PdgMin sMax socMin socMax socInit PG Pfl)
        powerSec2B powerSec2Bx powerSec2Bh powerSec2b0 x (Function.uncurry PdgMax) μStar ↔
      (intraDayOfPowerY' Pfl ((y ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inl)
          ((y ∘ (powerSec2ColEquiv N_G N_DG N_S L B nT).symm) ∘ Sum.inr)).Feasible
        rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax PGplusMax
        PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin PchMax
        PdchMin PdchMax ∧ y ∘ Sum.inr = μStar := by
  rw [mem_weaklyConnectedFixedSlice_iff, mem_weaklyConnectedSet_powerSec2_iff hReact hE]

end WeaklyConnectedEquiv
end Section2Bridge

section Assumption1AndCorollaries
variable {B L N_G N_DG N_S : Type*} {nT : ℕ}

section Assumption1Defs
variable [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
variable [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG] [DecidableEq N_S]
variable (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
variable (src dst : L → B) (reactance sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
variable (PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ)
variable (Pforecast PdgMin Pplus : N_DG → Fin nT → ℝ) (R : ℝ)
variable (socMin socMax : N_S → Fin nT → ℝ) (socInit E : N_S → ℝ) (ΔT : ℝ)
variable (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
variable (rPlus rMinus : N_G → Fin nT → ℝ) (psl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ)
variable (βMinus βPlus : N_DG × Fin nT → ℝ)

/-- Assumption 1 (box boundedness of $\Omega$ and dual bounds $\beta_{DG} \in [\beta^-, \beta^+]$)
for the continuous LP relaxation (21). -/
@[expose] def SatisfiesPowerLPAssumption1 : Prop :=
  (∀ PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R,
    IsBoxBounded (Function.uncurry PdgMin) (Function.uncurry Pplus) (Function.uncurry PdgMax) ∧
      ∀ i t, 0 ≤ PdgMax i t) ∧
    ∀ PG Pfl, (PG, Pfl) ∈ dayAheadFeasibleSet Pd Pforecast PGmin PGmax →
      ∀ PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R, ∀ v : ℝ,
        (∀ z : IntraDaySchedule N_G N_DG N_S L B nT,
          z.LPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
            PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT
            PchMin PchMax PdchMin PdchMax → v ≤ z.obj rPlus rMinus psl Pfl fPlus fMinus) →
        ∃ (α : PowerRow B L N_G N_DG N_S nT → ℝ) (βDG : N_DG × Fin nT → ℝ),
          IsPowerThirdLevelDualFeasible (powerA' rootBus genBus storageBus src dst reactance E ΔT
              PchMin PchMax PdchMin PdchMax) (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
            (powerc rPlus rMinus psl fPlus fMinus) α βDG ∧ IsBoxBounded βMinus βPlus βDG ∧
            v ≤ powerThirdLevelDualObj (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast
              PdgMin sMax socMin socMax socInit PG Pfl) (Function.uncurry PdgMax) α βDG

/-- Assumption 1 (box boundedness of $\Omega$ and dual bounds $\beta_{DG} \in [\beta^-, \beta^+]$)
on fixed binary slice $\mu^*$. -/
@[expose] def SatisfiesPowerMIPAssumption1 (μStar : PowerBinVar N_S nT → ℝ) : Prop :=
  (∀ PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R,
    IsBoxBounded (Function.uncurry PdgMin) (Function.uncurry Pplus) (Function.uncurry PdgMax) ∧
      ∀ i t, 0 ≤ PdgMax i t) ∧
    ∀ PG Pfl, (PG, Pfl) ∈ dayAheadFeasibleSet Pd Pforecast PGmin PGmax →
      ∀ PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R, ∀ v : ℝ,
        (∀ z : IntraDaySchedule N_G N_DG N_S L B nT,
          z.Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
            PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT
            PchMin PchMax PdchMin PdchMax →
          (∀ s t, z.μch s t = μStar (Sum.inl (s, t)) ∧ z.μdch s t = μStar (Sum.inr (s, t))) →
          v ≤ z.obj rPlus rMinus psl Pfl fPlus fMinus) →
        ∃ (α : PowerRow B L N_G N_DG N_S nT ⊕ (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT) → ℝ)
            (βDG : N_DG × Fin nT → ℝ),
          IsPowerThirdLevelDualFeasible (Matrix.fromRows (powerA' rootBus genBus storageBus src dst
              reactance E ΔT PchMin PchMax PdchMin PdchMax)
              (binaryFixingMatrix (PowerContVar N_G N_DG N_S L B nT) (PowerBinVar N_S nT)))
            (Matrix.fromRows (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
              (0 : Matrix (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT) (N_DG × Fin nT) ℝ))
            (powerc rPlus rMinus psl fPlus fMinus) α βDG ∧ IsBoxBounded βMinus βPlus βDG ∧
            v ≤ powerThirdLevelDualObj (Sum.elim (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin
              Pforecast PdgMin sMax socMin socMax socInit PG Pfl) (binaryFixingRhs μStar))
              (Function.uncurry PdgMax) α βDG

end Assumption1Defs

/-- Dot product against `Sum.elim u 0` drops the right block `w`. -/
theorem sum_elim_zero_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u v : α → ℝ) (w : β → ℝ) : Sum.elim u 0 ⬝ᵥ Sum.elim v w = u ⬝ᵥ v := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

private lemma isPowerThirdLevelDualFeasible_iff_sec2 {m Y' : Type*}
    [Fintype m] [Fintype N_DG] [DecidableEq N_DG] (A' : Matrix m Y' ℝ)
    (aDG : Matrix m (N_DG × Fin nT) ℝ) (c : Y' → ℝ) (α : m → ℝ) (βDG : N_DG × Fin nT → ℝ) :
    IsPowerThirdLevelDualFeasible A' aDG c α βDG ↔ IsThirdLevelDualFeasible (Matrix.fromCols A' aDG)
      (Matrix.fromCols (0 : Matrix (N_DG × Fin nT) Y' ℝ)
        (-(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ))) (Sum.elim c 0) α βDG := by
  rw [isPowerThirdLevelDualFeasible_iff, isThirdLevelDualFeasible_iff]
  have hEq : ((Matrix.fromCols A' aDG)ᵀ *ᵥ α + (Matrix.fromCols (0 : Matrix (N_DG × Fin nT) Y' ℝ)
      (-(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ)))ᵀ *ᵥ βDG = Sum.elim c 0) ↔
      (A'ᵀ *ᵥ α = c ∧ ∀ it : N_DG × Fin nT, (aDGᵀ *ᵥ α) it - βDG it = 0) := by
    rw [funext_iff, Sum.forall, funext_iff]; constructor
    · rintro ⟨hL, hR⟩
      refine ⟨fun y'col ↦ ?_, fun it ↦ ?_⟩
      · have h := hL y'col
        simpa only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.fromCols_apply_inl, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Sum.elim_inl] using h
      · have h := hR it
        simpa only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.one_apply, neg_mul, ite_mul,
          one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Sum.elim_inr, Pi.zero_apply, sub_eq_add_neg] using h
    · rintro ⟨hc, ha⟩
      refine ⟨fun y'col ↦ ?_, fun it ↦ ?_⟩
      · simpa only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.fromCols_apply_inl, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Sum.elim_inl] using hc y'col
      · simpa only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.one_apply, neg_mul, ite_mul,
          one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Sum.elim_inr, Pi.zero_apply, sub_eq_add_neg] using ha it
  rw [hEq]; tauto

private lemma powerThirdLevelDualObj_eq_sec2 {ιX m : Type*} [Fintype ιX] [Fintype m]
    [Fintype N_DG] [DecidableEq N_DG] (b : m → ℝ) (x : ιX → ℝ) (PdgMax : N_DG × Fin nT → ℝ)
    (α : m → ℝ) (βDG : N_DG × Fin nT → ℝ) : powerThirdLevelDualObj b PdgMax α βDG =
      thirdLevelDualObj b (0 : Matrix (N_DG × Fin nT) ιX ℝ)
        (-(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ)) 0 x PdgMax α βDG := by
  rw [powerThirdLevelDualObj_apply, thirdLevelDualObj_apply]
  have hRhs : thirdLevelRhs (0 : Matrix (N_DG × Fin nT) ιX ℝ) (-(1 : Matrix (N_DG × Fin nT) _ ℝ))
      0 x PdgMax = -PdgMax := by
    ext it; rw [thirdLevelRhs_apply]
    simp only [Pi.zero_apply, Matrix.zero_mulVec, Matrix.transpose_neg, Matrix.transpose_one,
      neg_mulVec, Matrix.one_mulVec, zero_add, add_zero, Pi.neg_apply]
  rw [hRhs, neg_dotProduct, ← sub_eq_add_neg]; rfl

private lemma powerSec2_dualFeas_of_fixedBinary {m : Type*} [Fintype m]
    [Fintype N_DG] [Fintype N_S] [DecidableEq N_DG] [DecidableEq N_S]
    (A' : Matrix m (PowerY' N_G N_DG N_S L B nT) ℝ) (aDG : Matrix m (N_DG × Fin nT) ℝ)
    (c : PowerY' N_G N_DG N_S L B nT → ℝ)
    (α : m ⊕ (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT) → ℝ) (βDG : N_DG × Fin nT → ℝ)
    (hDual : IsPowerThirdLevelDualFeasible (Matrix.fromRows A' (binaryFixingMatrix
        (PowerContVar N_G N_DG N_S L B nT) (PowerBinVar N_S nT)))
      (Matrix.fromRows aDG (0 : Matrix (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT) (N_DG × Fin nT) ℝ))
      c α βDG) :
    IsThirdLevelDualFeasible (Matrix.fromRows ((Matrix.fromCols A' aDG).submatrix id
        (powerSec2ColEquiv N_G N_DG N_S L B nT)) (binaryFixingMatrix
        (PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT)) (PowerBinVar N_S nT)))
      powerSec2B (Sum.elim c 0 ∘ powerSec2ColEquiv N_G N_DG N_S L B nT) α βDG := by
  rw [isPowerThirdLevelDualFeasible_iff] at hDual; rw [isThirdLevelDualFeasible_iff]
  refine ⟨?_, hDual.2.2.1, hDual.2.2.2⟩; ext col; rcases col with (v | it) | b
  · simpa only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.submatrix_apply, id_eq,
      powerSec2B, powerSec2ColEquiv, Equiv.coe_fn_mk, Matrix.fromCols_apply_inl, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, Function.comp_apply, Sum.elim_inl,
      binaryFixingMatrix_def, Matrix.of_apply] using congrFun hDual.1 (Sum.inl v)
  · have hR := hDual.2.1 it; simp only [mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero] at hR
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.submatrix_apply, id_eq, powerSec2B, powerSec2ColEquiv, Equiv.coe_fn_mk,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.one_apply, neg_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply, Sum.elim_inr, binaryFixingMatrix_def, Matrix.of_apply,
      Finset.sum_const_zero, add_zero]
    linarith
  · simpa only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.submatrix_apply, id_eq,
      powerSec2B, powerSec2ColEquiv, Equiv.coe_fn_mk, Matrix.fromCols_apply_inl, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, Function.comp_apply, Sum.elim_inl,
      binaryFixingMatrix_def, Matrix.of_apply] using congrFun hDual.1 (Sum.inr b)

private lemma sum_ite_diagonal_left {ι : Type*} [Fintype ι] [DecidableEq ι] (f v : ι → ℝ) (j : ι) :
    (∑ i : ι, f i * (Matrix.diagonal v) i j) = f j * v j := by
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma sum_ite_diagonal_right {ι : Type*} [Fintype ι] [DecidableEq ι] (f v : ι → ℝ) (i : ι) :
    (∑ j : ι, f j * (Matrix.diagonal v) i j) = f i * v i := by
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma sum_sum_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, a i * b j * (Matrix.diagonal c) i j) = ∑ i : ι, a i * b i * c i :=
  Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

section PowerRootBusRecessionRay

/-- Explicit root-bus recession ray $d' \in \mathbb{R}^{Y'}$ at `dgBus i = rootBus`. -/
@[expose] def powerRootBusRecessionRay [DecidableEq N_DG] (i : N_DG) (t' : Fin nT) :
    PowerY' N_G N_DG N_S L B nT → ℝ
  | Sum.inl (.pdgPlus j s) => if j = i ∧ s = t' then 1 else 0
  | Sum.inl (.deltaPsl s) => if s = t' then -1 else 0
  | _ => 0

/-- Objective cost `powerc ⬝ᵥ powerRootBusRecessionRay i t'` equals `fPlus i - psl t'`. -/
theorem powerc_dotProduct_powerRootBusRecessionRay [Fintype N_G] [Fintype N_DG] [Fintype N_S]
    [Fintype L] [Fintype B] [DecidableEq N_DG] (rPlus rMinus : N_G → Fin nT → ℝ)
    (psl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ) (i : N_DG) (t' : Fin nT) :
    powerc rPlus rMinus psl fPlus fMinus ⬝ᵥ
        powerRootBusRecessionRay (N_G := N_G) (N_S := N_S) (L := L) (B := B) i t' =
      fPlus i - psl t' := by
  rw [powerc_dotProduct_eq]
  simp only [powerRootBusRecessionRay, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
  have h1 : ∀ t : Fin nT, (∑ j : N_DG, fPlus j * (if j = i ∧ t = t' then (1 : ℝ) else 0)) =
      if t = t' then fPlus i else 0 := fun t ↦ by by_cases ht : t = t' <;> simp [ht]
  simp_rw [h1, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]; ring

/-- Root-bus recession ray feasibility when `dgBus i = rootBus`:
$A' d' + a_{DG} e_{i, t'} \geq 0$. -/
theorem powerRootBus_recessionRay [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG]
    [Fintype N_S] [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG]
    [DecidableEq N_S] (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance : L → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ) (i : N_DG) (t' : Fin nT)
    (hdg : dgBus i = rootBus) (r : PowerRow B L N_G N_DG N_S nT) :
    0 ≤ (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax *ᵥ
        powerRootBusRecessionRay (N_G := N_G) (N_S := N_S) (L := L) (B := B) i t') r +
      poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus r (i, t') := by
  have hSingle : (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus *ᵥ
      Pi.single (i, t') (1 : ℝ)) r = poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus r
      (i, t') := by rw [mulVec, dotProduct]; simp [Pi.single_apply]
  rw [← hSingle, ← Pi.add_apply, powerA'_mulVec_add_poweraDG_mulVec]; cases r with
  | eq11c p j s =>
    simp only [powerRootBusRecessionRay, Pi.single_apply, Prod.mk.injEq]
    by_cases hj : j = i <;> by_cases hs : s = t' <;> simp_all
  | lb11d j s => simp only [Pi.single_apply]; split_ifs <;> norm_num
  | eq11e p s =>
    simp only [powerRootBusRecessionRay, add_zero, sub_zero, Finset.sum_const_zero]
    by_cases hs : s = t' <;> [ (subst hs; simp); simp [hs] ]
  | lb12c j s => simp only [powerRootBusRecessionRay]; split_ifs <;> norm_num
  | eq13ab p k s =>
    simp only [powerRootBusRecessionRay, Pi.single_apply, Prod.mk.injEq, nodalNetOutflow_apply,
      sub_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add]
    by_cases hs : s = t'
    · subst hs
      rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      by_cases hk : k = rootBus <;> [ (subst hk; simp [hdg]); simp [hdg, hk, Ne.symm hk] ]
    · simp [hs]
  | _ => simp [powerRootBusRecessionRay, powerProjμch_apply, powerProjμdch_apply]

/-- Fixed-binary extension of `powerRootBus_recessionRay`. -/
theorem powerRootBus_recessionRay_fixedBinary [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG]
    [Fintype N_S] [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG]
    [DecidableEq N_S] (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
    (src dst : L → B) (reactance : L → ℝ) (E : N_S → ℝ) (ΔT : ℝ)
    (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ) (i : N_DG) (t' : Fin nT)
    (hdg : dgBus i = rootBus)
    (r : PowerRow B L N_G N_DG N_S nT ⊕ (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT)) :
    0 ≤ (Matrix.fromRows (powerA' rootBus genBus storageBus src dst reactance E ΔT
          PchMin PchMax PdchMin PdchMax) (binaryFixingMatrix
          (PowerContVar N_G N_DG N_S L B nT) (PowerBinVar N_S nT)) *ᵥ
        powerRootBusRecessionRay (N_G := N_G) (N_S := N_S) (L := L) (B := B) i t') r +
      (Matrix.fromRows (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
        (0 : Matrix (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT) (N_DG × Fin nT) ℝ)) r (i, t') := by
  rcases r with r | (st | st)
  · simpa [Matrix.fromRows_mulVec] using
      powerRootBus_recessionRay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdg r
  · simp [Matrix.fromRows_mulVec, binaryFixingMatrix_mulVec_inl, powerRootBusRecessionRay]
  · simp [Matrix.fromRows_mulVec, binaryFixingMatrix_mulVec_inr, powerRootBusRecessionRay]

end PowerRootBusRecessionRay

section TriLevelValues
variable [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype L] [DecidableEq B]
variable (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B) (storageBus : N_S → B)
variable (src dst : L → B) (reactance sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
variable (PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ)
variable (Pforecast PdgMin Pplus : N_DG → Fin nT → ℝ) (R : ℝ) (socMin socMax : N_S → Fin nT → ℝ)
variable (socInit E : N_S → ℝ) (ΔT : ℝ) (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
variable (rPlus rMinus : N_G → Fin nT → ℝ) (psl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ)

/-- Worst-case second/third-level LP relaxation value at fixed $(P_G, P_{fl})$. -/
@[expose] noncomputable def triLevelPowerLPWorstCaseValue : EReal :=
  ⨆ PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R, ⨅ z ∈ {z : IntraDaySchedule N_G N_DG N_S
    L B nT | z.LPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
      PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin PchMax
      PdchMin PdchMax}, ((z.obj rPlus rMinus psl Pfl fPlus fMinus : ℝ) : EReal)

/-- Worst-case second/third-level MIP value at fixed day-ahead decision $(P_G, P_{fl})$. -/
@[expose] noncomputable def triLevelPowerWorstCaseValue : EReal :=
  ⨆ PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R, ⨅ z ∈ {z : IntraDaySchedule N_G N_DG N_S
    L B nT | z.Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
      PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin PchMax
      PdchMin PdchMax}, ((z.obj rPlus rMinus psl Pfl fPlus fMinus : ℝ) : EReal)

end TriLevelValues

/-- Full tri-level LP-relaxed robust optimization value for the power-system model in `EReal`. -/
@[expose] noncomputable def triLevelPowerLPRobustOptValue [Fintype B] [Fintype N_G] [Fintype N_DG]
    [Fintype N_S] [Fintype L] [DecidableEq B] (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B)
    (storageBus : N_S → B) (src dst : L → B) (reactance sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
    (PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ)
    (Pforecast PdgMin Pplus : N_DG → Fin nT → ℝ) (R : ℝ) (socMin socMax : N_S → Fin nT → ℝ)
    (socInit E : N_S → ℝ) (ΔT : ℝ) (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (cG2 cG1 cG0 : N_G → Fin nT → ℝ) (pfl : Fin nT → ℝ) (rPlus rMinus : N_G → Fin nT → ℝ)
    (psl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ) : EReal :=
  ⨅ x ∈ dayAheadFeasibleSet Pd Pforecast PGmin PGmax,
    (dayAheadObj cG2 cG1 cG0 pfl x.1 x.2 : EReal) +
    triLevelPowerLPWorstCaseValue rootBus genBus dgBus storageBus src dst reactance sMax Pd x.1
      PGmin PGmax PGplusMax PGminusMin x.2 Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus

/-- Full tri-level adjustable robust optimization value for the power-system model in `EReal`. -/
@[expose] noncomputable def triLevelPowerRobustOptValue [Fintype B] [Fintype N_G] [Fintype N_DG]
    [Fintype N_S] [Fintype L] [DecidableEq B] (rootBus : B) (genBus : N_G → B) (dgBus : N_DG → B)
    (storageBus : N_S → B) (src dst : L → B) (reactance sMax : L → ℝ) (Pd : B → Fin nT → ℝ)
    (PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ)
    (Pforecast PdgMin Pplus : N_DG → Fin nT → ℝ) (R : ℝ) (socMin socMax : N_S → Fin nT → ℝ)
    (socInit E : N_S → ℝ) (ΔT : ℝ) (PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ)
    (cG2 cG1 cG0 : N_G → Fin nT → ℝ) (pfl : Fin nT → ℝ) (rPlus rMinus : N_G → Fin nT → ℝ)
    (psl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ) : EReal :=
  ⨅ x ∈ dayAheadFeasibleSet Pd Pforecast PGmin PGmax,
    (dayAheadObj cG2 cG1 cG0 pfl x.1 x.2 : EReal) +
    triLevelPowerWorstCaseValue rootBus genBus dgBus storageBus src dst reactance sMax Pd x.1 PGmin
      PGmax PGplusMax PGminusMin x.2 Pforecast PdgMin Pplus R socMin socMax socInit E ΔT PchMin
      PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus

/-- Lift a real `sInf` upper bound on a nonempty image to an `EReal` `iInf` upper bound. -/
theorem iInf_coe_le_of_csInf_le {α : Type*} (S : Set α) (f : α → ℝ) (hNe : S.Nonempty)
    {b : ℝ} (hb : sInf (f '' S) ≤ b) : (⨅ x ∈ S, (f x : EReal)) ≤ (b : EReal) := by
  refine le_trans (le_of_forall_gt_imp_ge_of_dense fun μ hμ ↦ ?_) (EReal.coe_le_coe_iff.mpr hb)
  rcases EReal.lt_iff_exists_real_btwn.mp hμ with ⟨r, hvr, hrμ⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxr⟩ := exists_lt_of_csInf_lt (hNe.image _) (EReal.coe_lt_coe_iff.mp hvr)
  exact le_trans (iInf₂_le x hx) (le_of_lt (lt_trans (EReal.coe_lt_coe_iff.mpr hxr) hrμ))

section PowerBridges
variable {kΩ : Type*} [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
variable [Fintype kΩ] [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG]
variable [DecidableEq N_S] [DecidableEq kΩ]
variable {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
variable {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
variable {PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ}
variable {Pforecast PdgMin Pplus : N_DG → Fin nT → ℝ} {R : ℝ}
variable {socMin socMax : N_S → Fin nT → ℝ} {socInit E : N_S → ℝ} {ΔT : ℝ}
variable {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}

section AssumptionBridges
variable {rPlus rMinus : N_G → Fin nT → ℝ} {psl : Fin nT → ℝ} {fPlus fMinus : N_DG → ℝ}
variable {βMinus βPlus : N_DG × Fin nT → ℝ}

/-- Bridge from `SatisfiesPowerLPAssumption1` to Section 2's `SatisfiesHAndBetaBounds`. -/
theorem satisfiesHAndBetaBounds_of_powerLPAssumption1 {AΩ : Matrix (N_DG × Fin nT) kΩ ℝ}
    {bΩ : kΩ → ℝ} {PG : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ} (hReact : ∀ e : L, 0 < reactance e)
    (hE : ∀ s : N_S, 0 < E s) (hDA : IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl)
    (hΩ_rep : ∀ PdgMax : N_DG → Fin nT → ℝ, PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      Function.uncurry PdgMax ∈ ambiguityPolytope AΩ (1 : Matrix kΩ kΩ ℝ) bΩ)
    (hAss : SatisfiesPowerLPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax Pd
      PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus) :
    SatisfiesHAndBetaBounds {Sum.elim (Function.uncurry PG) Pfl} (Matrix.fromCols (powerA' rootBus
      genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax) (poweraDG (L := L)
      (N_G := N_G) (N_S := N_S) dgBus)) (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin
      Pforecast PdgMin sMax socMin socMax socInit PG Pfl) (Matrix.fromCols (0 : Matrix
      (N_DG × Fin nT) (PowerY' N_G N_DG N_S L B nT) ℝ) (-(1 : Matrix (N_DG × Fin nT)
      (N_DG × Fin nT) ℝ))) (0 : Matrix (N_DG × Fin nT) ((N_G × Fin nT) ⊕ Fin nT) ℝ)
      (-(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ)) 0 (Sum.elim (powerc rPlus rMinus psl fPlus
      fMinus) 0) AΩ (1 : Matrix kΩ kΩ ℝ) bΩ (Function.uncurry PdgMin) (Function.uncurry Pplus)
      βMinus βPlus := by
  rw [satisfiesHAndBetaBounds_iff]; refine ⟨fun h hh ↦ ?_, fun x hx h hh v hv ↦ ?_⟩
  · have hFun : Function.uncurry (fun i t ↦ h (i, t)) = h := funext fun ⟨_, _⟩ ↦ rfl
    have hB := hAss.1 _ ((hΩ_rep (fun i t ↦ h (i, t))).mpr (by rw [hFun]; exact hh))
    exact hB.1
  · rcases hx with rfl
    have hFun : Function.uncurry (fun i t ↦ h (i, t)) = h := funext fun ⟨_, _⟩ ↦ rfl
    obtain ⟨α, βDG, hDual, hβBox, hvDual⟩ := hAss.2 PG Pfl (mem_dayAheadFeasibleSet_iff.mpr hDA) _
      ((hΩ_rep _).mpr (by rw [hFun]; exact hh)) v fun z hz ↦ by
        have hPr := (isPowerThirdLevelPrimalFeasible_powerY'OfIntraDay_iff_lpFeasible
          (PdgMax := fun i t ↦ h (i, t)) hReact hE z).mpr hz
        have hPr' := (isPowerThirdLevelPrimalFeasible_iff_general _ _ _
          (Sum.elim (Function.uncurry PG) Pfl) _ _ _).mp hPr
        rw [hFun] at hPr'
        have hS := hv _ hPr'
        rw [sum_elim_zero_dotProduct, powerc_dotProduct_powerY'OfIntraDay] at hS; exact hS
    refine ⟨α, βDG, (isPowerThirdLevelDualFeasible_iff_sec2 _ _ _ α βDG).mp hDual, hβBox, ?_⟩
    rw [← hFun, ← powerThirdLevelDualObj_eq_sec2 _ (Sum.elim (Function.uncurry PG) Pfl)]
    exact hvDual

/-- Bridge from `SatisfiesPowerMIPAssumption1` to Section 2's `SatisfiesHAndBetaBounds`. -/
theorem satisfiesHAndBetaBounds_of_powerMIPAssumption1 {μStar : PowerBinVar N_S nT → ℝ}
    {AΩ : Matrix (N_DG × Fin nT) kΩ ℝ} {bΩ : kΩ → ℝ} {PG : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (hDA : IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl) (hBin : IsBinaryVec μStar)
    (hΩ_rep : ∀ PdgMax : N_DG → Fin nT → ℝ, PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      Function.uncurry PdgMax ∈ ambiguityPolytope AΩ (1 : Matrix kΩ kΩ ℝ) bΩ)
    (hAss : SatisfiesPowerMIPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax Pd
      PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus μStar) :
    SatisfiesHAndBetaBounds {Sum.elim (Function.uncurry PG) Pfl} (Matrix.fromRows (powerSec2A'
      rootBus genBus dgBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (binaryFixingMatrix (PowerContVar N_G N_DG N_S L B nT ⊕ (N_DG × Fin nT))
      (PowerBinVar N_S nT))) (Sum.elim (powerSec2b' rootBus Pd PGmin PGmax PGplusMax PGminusMin
      Pforecast PdgMin sMax socMin socMax socInit PG Pfl) (binaryFixingRhs μStar))
      powerSec2B powerSec2Bx powerSec2Bh powerSec2b0 (powerSec2c rPlus rMinus psl fPlus fMinus)
      AΩ (1 : Matrix kΩ kΩ ℝ) bΩ (Function.uncurry PdgMin)
      (Function.uncurry Pplus) βMinus βPlus := by
  rw [satisfiesHAndBetaBounds_iff]; refine ⟨fun h hh ↦ ?_, fun x hx h hh v hv ↦ ?_⟩
  · have hFun : Function.uncurry (fun i t ↦ h (i, t)) = h := funext fun ⟨_, _⟩ ↦ rfl
    have hB := hAss.1 _ ((hΩ_rep (fun i t ↦ h (i, t))).mpr (by rw [hFun]; exact hh))
    exact hB.1
  · rcases hx with rfl
    have hFun : Function.uncurry (fun i t ↦ h (i, t)) = h := funext fun ⟨_, _⟩ ↦ rfl
    obtain ⟨α, βDG, hDual, hβBox, hvDual⟩ := hAss.2 PG Pfl (mem_dayAheadFeasibleSet_iff.mpr hDA) _
      ((hΩ_rep _).mpr (by rw [hFun]; exact hh)) v fun z hz hμ ↦ by
        have hMem : powerSec2Y (powerY'OfIntraDay z Pfl) (Function.uncurry z.Pdg) ∈
            weaklyConnectedFixedSlice (powerSec2A' rootBus genBus dgBus storageBus src dst
              reactance E ΔT PchMin PchMax PdchMin PdchMax) (powerSec2b' rootBus Pd PGmin PGmax
              PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax socInit PG Pfl) powerSec2B
              powerSec2Bx powerSec2Bh powerSec2b0 (Sum.elim (Function.uncurry PG) Pfl) h
              μStar := by
          rw [← hFun, mem_weaklyConnectedFixedSlice_powerSec2_iff hReact hE,
            intraDayOfPowerY'_powerSec2Y, intraDayOfPowerY'_powerY'OfIntraDay]
          exact ⟨hz, by ext (st | st) <;> [exact (hμ st.1 st.2).1; exact (hμ st.1 st.2).2]⟩
        have hS :=
          hv _ ((mem_weaklyConnectedFixedSlice_iff_isThirdLevelPrimalFeasible hBin).mp hMem)
        rw [powerSec2c_dotProduct_powerSec2Y, powerc_dotProduct_powerY'OfIntraDay] at hS; exact hS
    refine ⟨α, βDG, powerSec2_dualFeas_of_fixedBinary _ _ _ α βDG hDual, hβBox, ?_⟩
    dsimp only [powerSec2b', powerSec2Bx, powerSec2Bh, powerSec2b0]
    rw [← hFun, ← powerThirdLevelDualObj_eq_sec2 _ (Sum.elim (Function.uncurry PG) Pfl)]
    exact hvDual

end AssumptionBridges

section SingleLevelBridges
variable {AΩ : Matrix (N_DG × Fin nT) kΩ ℝ} {βMinus βPlus : N_DG × Fin nT → ℝ}
variable {PG : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ} {y' : PowerY' N_G N_DG N_S L B nT → ℝ}
variable {Pdg : N_DG × Fin nT → ℝ} {uBetaPlus uBetaMinus : N_DG × Fin nT → ℝ} {uΩ : kΩ → ℝ}
variable {env1 env2 env3 env4 : N_DG × Fin nT → ℝ}

/-- Bridge from `IsPowerSingleLevelLPFeasible` to `IsSingleLevelMcCormickLPFeasible`. -/
theorem isSingleLevelMcCormickLPFeasible_of_powerSingleLevelLPFeasible
    (hLP : IsPowerSingleLevelLPFeasible Pd Pforecast PGmin PGmax
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus) (powerb rootBus Pd PGmin PGmax PGplusMax
      PGminusMin Pforecast PdgMin sMax socMin socMax socInit PG Pfl) AΩ (Function.uncurry PdgMin)
      (Function.uncurry Pplus) βMinus βPlus PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3
      env4) : IsSingleLevelMcCormickLPFeasible {Sum.elim (Function.uncurry PG) Pfl}
      (Matrix.fromCols (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
        PdchMin PdchMax) (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus))
      (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
        socInit PG Pfl) (Matrix.fromCols (0 : Matrix (N_DG × Fin nT)
        (PowerY' N_G N_DG N_S L B nT) ℝ) (-(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ)))
      0 (-(1 : Matrix (N_DG × Fin nT) (N_DG × Fin nT) ℝ)) 0 AΩ (1 : Matrix kΩ kΩ ℝ)
      (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus
      (Sum.elim (Function.uncurry PG) Pfl) (Sum.elim y' Pdg) uBetaPlus uBetaMinus uΩ
      (Matrix.diagonal env1) (Matrix.diagonal env2) (Matrix.diagonal env3)
      (Matrix.diagonal env4) := by
  rw [isPowerSingleLevelLPFeasible_iff] at hLP; rw [isSingleLevelMcCormickLPFeasible_iff]
  rcases hLP with ⟨hA, hB, hUBeta, hAΩ, huΩ, hEnvSum, hEnvNeg, hEnvPos, _⟩
  refine ⟨fun r ↦ by simpa [Matrix.fromCols_mulVec] using hA r, fun j ↦ ?_,
    ⟨fun j ↦ (hUBeta j).1, fun j ↦ (hUBeta j).2⟩, fun i ↦ ?_,
    fun r ↦ by rw [Matrix.one_mulVec]; exact huΩ r, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    Set.mem_singleton _⟩
  · simp only [Matrix.zero_mulVec, zero_add, Pi.zero_apply, Matrix.fromCols_mulVec, neg_mulVec,
      Matrix.one_mulVec, Pi.neg_apply, Function.comp_apply, Sum.elim_inr,
      Finset.sum_add_distrib, sum_ite_diagonal_left]
    linarith [hB j]
  · simp only [Finset.sum_add_distrib, sum_ite_diagonal_right]; linarith [hAΩ i]
  · by_cases hij : i = j
    · subst hij; simp only [Matrix.neg_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      exact hEnvSum i
    · simp only [Matrix.neg_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij,
        neg_zero, add_zero, le_refl]
  · by_cases hij : i = j <;> [ (subst hij; simp [hEnvNeg]); simp [hij] ]
  · by_cases hij : i = j <;> [ (subst hij; simp [hEnvPos]); simp [hij] ]

/-- Bridge from `IsPowerSingleLevelMIPFeasible` to Section 2's `IsSingleLevelMIPFeasible`. -/
theorem isSingleLevelMIPFeasible_of_powerSingleLevelMIPFeasible
    (hMIP : IsPowerSingleLevelMIPFeasible Pd Pforecast PGmin PGmax
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus) (powerb rootBus Pd PGmin PGmax PGplusMax
      PGminusMin Pforecast PdgMin sMax socMin socMax socInit PG Pfl) AΩ (Function.uncurry PdgMin)
      (Function.uncurry Pplus) βMinus βPlus powerProjμch powerProjμdch PG Pfl y' Pdg uBetaPlus
      uBetaMinus uΩ env1 env2 env3 env4) :
    IsSingleLevelMIPFeasible {Sum.elim (Function.uncurry PG) Pfl} (powerSec2A' rootBus genBus dgBus
      storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax) (powerSec2b' rootBus Pd PGmin
      PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax socInit PG Pfl) powerSec2B
      powerSec2Bx powerSec2Bh powerSec2b0 AΩ (1 : Matrix kΩ kΩ ℝ) (Function.uncurry PdgMin)
      (Function.uncurry Pplus) βMinus βPlus (Sum.elim (Function.uncurry PG) Pfl) (powerSec2Y y' Pdg)
      uBetaPlus uBetaMinus uΩ (Matrix.diagonal env1) (Matrix.diagonal env2) (Matrix.diagonal env3)
      (Matrix.diagonal env4) := by
  rw [isPowerSingleLevelMIPFeasible_iff] at hMIP
  have hLP := isSingleLevelMcCormickLPFeasible_of_powerSingleLevelLPFeasible hMIP.1
  rw [isSingleLevelMcCormickLPFeasible_iff] at hLP
  rw [isSingleLevelMIPFeasible_iff, isSingleLevelMcCormickLPFeasible_iff]
  have hAeq := fromCols_submatrix_mulVec (powerA' rootBus genBus storageBus src dst reactance E ΔT
    PchMin PchMax PdchMin PdchMax) (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
    (powerSec2ColEquiv N_G N_DG N_S L B nT) y' Pdg
  change powerSec2A' rootBus genBus dgBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin
    PdchMax *ᵥ powerSec2Y y' Pdg = _ at hAeq
  refine ⟨⟨fun r ↦ by simpa [powerSec2b', hAeq, Matrix.fromCols_mulVec] using hLP.1 r,
    fun j ↦ by simpa [powerSec2Bx, powerSec2b0, powerSec2B_mulVec, Matrix.fromCols_mulVec,
      Matrix.zero_mulVec, Matrix.one_mulVec, neg_mulVec] using hLP.2.1 j,
    hLP.2.2.1, hLP.2.2.2.1, hLP.2.2.2.2.1, hLP.2.2.2.2.2.1, hLP.2.2.2.2.2.2.1,
    hLP.2.2.2.2.2.2.2.1, hLP.2.2.2.2.2.2.2.2⟩, ?_⟩
  rw [isBinaryVec_iff]; rintro (st | st)
  · simpa [powerSec2Y, powerSec2ColEquiv, powerProjμch_apply] using (hMIP.2 st).1
  · simpa [powerSec2Y, powerSec2ColEquiv, powerProjμdch_apply] using (hMIP.2 st).2

end SingleLevelBridges

section TriLevelEquiv
variable {rPlus rMinus : N_G → Fin nT → ℝ} {psl : Fin nT → ℝ} {fPlus fMinus : N_DG → ℝ}
variable {AΩ : Matrix (N_DG × Fin nT) kΩ ℝ} {bΩ : kΩ → ℝ}
variable {PG : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}

/-- Exact equality between `triLevelPowerWorstCaseValue` and `triLevelWorstCaseValue`. -/
theorem triLevelPowerWorstCaseValue_eq_sec2
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (hΩ_rep : ∀ PdgMax : N_DG → Fin nT → ℝ, PdgMax ∈ powerSystemAmbiguitySet Pplus
      Pforecast R ↔ Function.uncurry PdgMax ∈ ambiguityPolytope AΩ (1 : Matrix kΩ kΩ ℝ) bΩ) :
    triLevelPowerWorstCaseValue rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin
      PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin Pplus R socMin socMax socInit E ΔT PchMin
      PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus = triLevelWorstCaseValue (powerSec2A'
      rootBus genBus dgBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (powerSec2b' rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
      socInit PG Pfl) powerSec2B powerSec2Bx powerSec2Bh powerSec2b0 (powerSec2c rPlus rMinus psl
      fPlus fMinus) AΩ (1 : Matrix kΩ kΩ ℝ) bΩ (Sum.elim (Function.uncurry PG) Pfl) := by
  rw [triLevelWorstCaseValue_apply]; dsimp only [triLevelPowerWorstCaseValue]; apply le_antisymm
  · refine iSup₂_le fun PdgMax hPdgMax ↦ le_iSup₂_of_le (Function.uncurry PdgMax)
      ((hΩ_rep PdgMax).mp hPdgMax) (le_iInf₂ fun yPrimal hyP ↦ ?_)
    rw [mem_weaklyConnectedSet_powerSec2_iff hReact hE] at hyP
    refine iInf₂_le_of_le _ hyP ?_
    conv_rhs => rw [powerSec2Y_eq yPrimal]
    rw [powerSec2c_dotProduct_powerSec2Y, intraDayOfPowerY'_obj_eq]
  · refine iSup₂_le fun h hh ↦ ?_
    have hFun : Function.uncurry (fun i t ↦ h (i, t)) = h := funext fun ⟨_, _⟩ ↦ rfl
    refine le_iSup₂_of_le (fun i t ↦ h (i, t)) ((hΩ_rep _).mpr (by rw [hFun]; exact hh))
      (le_iInf₂ fun z hz ↦ iInf₂_le_of_le (powerSec2Y (powerY'OfIntraDay z Pfl)
        (Function.uncurry z.Pdg)) ?_ ?_)
    · rw [← hFun, mem_weaklyConnectedSet_powerSec2_iff hReact hE,
        intraDayOfPowerY'_powerSec2Y, intraDayOfPowerY'_powerY'OfIntraDay]; exact hz
    · rw [powerSec2c_dotProduct_powerSec2Y, powerc_dotProduct_powerY'OfIntraDay]

end TriLevelEquiv
end PowerBridges

/-- Exact equality between `singleLevelMcCormickObj` and `powerSingleLevelObj`. -/
theorem singleLevelMcCormickObj_eq_powerSingleLevelObj {kΩ : Type*} [Fintype N_G] [Fintype N_DG]
    [Fintype N_S] [Fintype L] [Fintype B] [Fintype kΩ] [DecidableEq N_DG]
    (cG2 cG1 cG0 : N_G → Fin nT → ℝ) (pfl : Fin nT → ℝ) (rPlus rMinus : N_G → Fin nT → ℝ)
    (psl : Fin nT → ℝ) (fPlus fMinus : N_DG → ℝ) (bΩ : kΩ → ℝ)
    (PdgMin Pplus βMinus βPlus : N_DG × Fin nT → ℝ) (PG : N_G → Fin nT → ℝ) (Pfl : Fin nT → ℝ)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (uBetaPlus uBetaMinus : N_DG × Fin nT → ℝ)
    (uΩ : kΩ → ℝ) (env1 env2 env3 env4 : N_DG × Fin nT → ℝ)
    (c : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ)
    (hc : c = powerc rPlus rMinus psl fPlus fMinus) :
    singleLevelMcCormickObj (fun x ↦ dayAheadObj cG2 cG1 cG0 pfl (Function.curry (x ∘ Sum.inl))
        (x ∘ Sum.inr)) βMinus βPlus bΩ (Sum.elim c 0) PdgMin Pplus
        (Sum.elim (Function.uncurry PG) Pfl) (Sum.elim y' Pdg) uBetaPlus uBetaMinus uΩ
        (Matrix.diagonal env1) (Matrix.diagonal env2) (Matrix.diagonal env3)
        (Matrix.diagonal env4) = powerSingleLevelObj cG2 cG1 cG0 pfl c bΩ PdgMin Pplus βMinus
        βPlus PG Pfl y' uBetaPlus uBetaMinus uΩ env1 env2 env3 env4 := by
  subst hc; rw [singleLevelMcCormickObj_apply, secondLevelMcCormickDualObj_apply,
    powerSingleLevelObj_apply, sum_elim_zero_dotProduct]
  have hPG : Function.curry (Sum.elim (Function.uncurry PG) Pfl ∘ Sum.inl) = PG := rfl
  have hPfl : Sum.elim (Function.uncurry PG) Pfl ∘ Sum.inr = Pfl := rfl
  rw [hPG, hPfl]
  simp only [Finset.sum_add_distrib, sum_sum_diagonal_mul, dotProduct]; ring_nf

end Assumption1AndCorollaries

end Papers.arxiv_2302_13962
