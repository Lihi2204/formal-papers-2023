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

public import Papers.arxiv_2302_13962.PowerSystemsDuality
public import Papers.arxiv_2302_13962.PowerSystemsMulVec

/-!
# Schedule Equivalences for Section 3 Concrete Matrices

Exact equivalences between the Section 3 concrete matrix LP (`powerA'`, `poweraDG`, `powerb`,
`powerc`) and `IntraDaySchedule.LPFeasible`, `IntraDaySchedule.Feasible`, and binary-fixed
third-level slices, together with direct root-bus dual multiplier bounds (Section 3 Lemma 1) on
the concrete third-level primal/dual LPs (16)–(17).

## Main results

- `isPowerThirdLevelPrimalFeasible_power_iff_lpFeasible`
- `isPowerThirdLevelPrimalFeasible_powerY'OfIntraDay_iff_lpFeasible`
- `isPowerThirdLevelPrimalFeasible_power_and_binary_iff`
- `isPowerThirdLevelFixedBinary_iff_intraDay`
- `powerThirdLevelDual_rootBus_lowerBound`
- `powerThirdLevelDual_rootBus_bounds_of_zeroGap`
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

section Equivalences
variable {B L N_G N_DG N_S : Type*} {nT : ℕ}
variable [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
variable [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG] [DecidableEq N_S]
variable {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
variable {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
variable {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
variable {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
variable {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
variable {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}

private lemma bool_sgn_le_iff (lhs rhs : ℝ) :
    (∀ p : Bool, (if p then (1 : ℝ) else -1) * rhs ≤ (if p then (1 : ℝ) else -1) * lhs) ↔
      lhs = rhs := by
  refine ⟨fun h ↦ ?_, fun h p ↦ by rw [h]⟩; have h1 := h true; have h2 := h false
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h1 h2; linarith

private lemma bool_bnd_le_iff (lb ub x : ℝ) :
    (∀ u : Bool, (if u then -ub else lb) ≤ (if u then (-1 : ℝ) else 1) * x) ↔
      lb ≤ x ∧ x ≤ ub := by
  refine ⟨fun h ↦ ?_, fun ⟨_h1, _h2⟩ u ↦ by
    cases u <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] <;> linarith⟩
  have h1 := h false; have h2 := h true
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Equivalence between third-level LP matrix feasibility and `IntraDaySchedule.LPFeasible`. -/
theorem isPowerThirdLevelPrimalFeasible_power_iff_lpFeasible
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ) :
    IsPowerThirdLevelPrimalFeasible
        (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
        (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
        (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
          socInit PG Pfl) (Function.uncurry PdgMax) y' Pdg ↔
      (intraDayOfPowerY' Pfl y' Pdg).LPFeasible rootBus genBus dgBus storageBus src dst reactance
        sMax Pd PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax
        socInit E ΔT PchMin PchMax PdchMin PdchMax := by
  rw [isPowerThirdLevelPrimalFeasible_iff, IntraDaySchedule.lpFeasible_iff,
    isIntraDayLPFeasible_iff, satisfiesGenAndDGOutputConstraints_iff,
    satisfiesOperationConstraints_iff, satisfiesDCPowerFlowConstraints_iff,
    satisfiesBranchThermalConstraints_iff, satisfiesStorageLPRelaxConstraints_iff]
  have hpBranch : (intraDayOfPowerY' Pfl y' Pdg).pBranch = fun e t ↦ y' (.inl (.pBranch e t)) := rfl
  have hSoc : (intraDayOfPowerY' Pfl y' Pdg).soc = fun s t ↦ y' (.inl (.soc s t)) := rfl
  simp_rw [powerA'_mulVec_add_poweraDG_mulVec]; constructor
  · rintro ⟨hRow, hPdgMax⟩
    simp only [intraDayOfPowerY'_PGreg, intraDayOfPowerY'_PGplus, intraDayOfPowerY'_PGminus,
      intraDayOfPowerY'_Pdg, intraDayOfPowerY'_PdgPlus, intraDayOfPowerY'_PdgMinus,
      intraDayOfPowerY'_Psl, intraDayOfPowerY'_Pch, intraDayOfPowerY'_Pdch, hSoc,
      intraDayOfPowerY'_μch, intraDayOfPowerY'_μdch, hpBranch, intraDayOfPowerY'_θ]
    refine ⟨⟨fun g t ↦ by linarith [(bool_sgn_le_iff _ _).mp fun p ↦ hRow (.eq11a p g t)],
      fun g t ↦ (bool_bnd_le_iff _ _ _).mp fun u ↦ hRow (.bnd11b u g t),
      fun i t ↦ by linarith [(bool_sgn_le_iff _ _).mp fun p ↦ hRow (.eq11c p i t)],
      fun i t ↦ ⟨hRow (.lb11d i t), neg_le_neg_iff.mp (hPdgMax (i, t))⟩, fun t ↦ ?_⟩,
      ⟨fun g t ↦ (bool_bnd_le_iff _ _ _).mp fun u ↦ hRow (.bnd12a u g t),
       fun g t ↦ (bool_bnd_le_iff _ _ _).mp fun u ↦ by
         simpa only [powerb_bnd12b, neg_zero] using hRow (.bnd12b u g t),
       fun i t ↦ hRow (.lb12c i t),
       fun i t ↦ by have hu := hRow (.ub12d i t); rw [powerb_ub12d] at hu; linarith⟩,
      ⟨fun k hk t ↦ ?_, fun t ↦ ?_, fun e ↦ ⟨hReact e, fun t ↦ by
        have h := (bool_sgn_le_iff _ 0).mp fun p ↦ by
          simpa only [powerb_eq13c, mul_zero] using hRow (.eq13c p e t)
        linarith⟩⟩,
      fun e t ↦ (bool_bnd_le_iff (-sMax e) (sMax e) _).mp fun u ↦ by
        simpa only [powerb_bnd14a, ite_self] using hRow (.bnd14a u e t),
      ⟨hE, fun s t ↦ (bool_bnd_le_iff _ _ _).mp fun u ↦ hRow (.bnd15a u s t), fun s t ↦ ?_,
       fun s t ↦ ⟨hRow (.nonneg15c true s t), hRow (.nonneg15c false s t)⟩,
       fun s t ↦ ⟨(bool_bnd_le_iff 0 1 _).mp fun u ↦ hRow (.unit15d u true s t),
         (bool_bnd_le_iff 0 1 _).mp fun u ↦ hRow (.unit15d u false s t)⟩,
       fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ by
        have hu := hRow (.ub15g s t)
        rw [powerb_ub15g] at hu; simp only [powerProjμch_apply, powerProjμdch_apply] at hu
        linarith⟩⟩
    · have h := (bool_sgn_le_iff _ 0).mp fun p ↦ by
        simpa only [powerb_eq11e, mul_zero] using hRow (.eq11e p t)
      linarith
    · have h := (bool_sgn_le_iff _ _).mp fun p ↦ by
        simpa only [powerb_eq13ab, hk, ↓reduceIte, sub_zero] using hRow (.eq13ab p k t)
      linarith
    · have h := (bool_sgn_le_iff _ _).mp fun p ↦ by
        simpa only [powerb_eq13ab, ↓reduceIte] using hRow (.eq13ab p rootBus t)
      linarith
    · have h := (bool_sgn_le_iff _ _).mp fun p ↦ hRow (.eq15b p s t); rw [storagePrevSoc_def]
      split_ifs at h ⊢ <;> linear_combination h
    · have hl := hRow (.bnd15e false s t); have hu := hRow (.bnd15e true s t)
      rw [powerb_bnd15e] at hl hu
      simp only [powerProjμch_apply, Bool.false_eq_true, ↓reduceIte] at hl hu
      rw [neg_mul, mul_comm (PchMin s t)] at hl; rw [mul_comm (PchMax s t)] at hu
      exact ⟨by linarith, by linarith⟩
    · have hl := hRow (.bnd15f false s t); have hu := hRow (.bnd15f true s t)
      rw [powerb_bnd15f] at hl hu
      simp only [powerProjμdch_apply, Bool.false_eq_true, ↓reduceIte] at hl hu
      rw [neg_mul, mul_comm (PdchMin s t)] at hl; rw [mul_comm (PdchMax s t)] at hu
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨⟨h11a, h11b, h11c, h11d, h11e⟩, ⟨h12a, h12b, h12c, h12d⟩,
      ⟨h13n, h13r, h13c⟩, h14, ⟨_, h15a, h15b, h15c, h15d, h15e, h15f, h15g⟩⟩
    refine ⟨fun r ↦ ?_, fun ⟨i, t⟩ ↦ neg_le_neg (h11d i t).2⟩
    simp only [intraDayOfPowerY'_PGreg, intraDayOfPowerY'_PGplus, intraDayOfPowerY'_PGminus,
      intraDayOfPowerY'_Pdg, intraDayOfPowerY'_PdgPlus, intraDayOfPowerY'_PdgMinus,
      intraDayOfPowerY'_Psl, intraDayOfPowerY'_Pch, intraDayOfPowerY'_Pdch, hSoc,
      intraDayOfPowerY'_μch, intraDayOfPowerY'_μdch, hpBranch, intraDayOfPowerY'_θ] at *
    cases r with
    | eq11a p g t =>
      rw [powerb_eq11a]; refine (bool_sgn_le_iff _ _).mpr ?_ p; linarith [h11a g t]
    | bnd11b u g t => exact (bool_bnd_le_iff _ _ _).mpr (h11b g t) u
    | eq11c p i t =>
      rw [powerb_eq11c]; refine (bool_sgn_le_iff _ _).mpr ?_ p; linarith [h11c i t]
    | lb11d i t => exact (h11d i t).1
    | eq11e p t =>
      rw [powerb_eq11e, ← mul_zero (if p then (1 : ℝ) else -1)]
      refine (bool_sgn_le_iff _ 0).mpr ?_ p; linarith [h11e t]
    | bnd12a u g t => exact (bool_bnd_le_iff _ _ _).mpr (h12a g t) u
    | bnd12b u g t =>
      simpa only [powerb_bnd12b, neg_zero] using (bool_bnd_le_iff _ _ _).mpr (h12b g t) u
    | lb12c i t => exact h12c i t
    | ub12d i t => have := h12d i t; rw [powerb_ub12d]; linarith
    | eq13ab p k t =>
      by_cases hk : k = rootBus
      · subst hk; rw [powerb_eq13ab]; simp only [↓reduceIte]
        refine (bool_sgn_le_iff _ _).mpr ?_ p; linarith [h13r t]
      · rw [powerb_eq13ab]; simp only [hk, ↓reduceIte, sub_zero]
        refine (bool_sgn_le_iff _ _).mpr ?_ p; linarith [h13n k hk t]
    | eq13c p e t =>
      rw [powerb_eq13c, ← mul_zero (if p then (1 : ℝ) else -1)]
      refine (bool_sgn_le_iff _ 0).mpr ?_ p; linarith [(h13c e).2 t]
    | bnd14a u e t =>
      simpa only [powerb_bnd14a, ite_self] using (bool_bnd_le_iff _ _ _).mpr (h14 e t) u
    | bnd15a u s t => exact (bool_bnd_le_iff _ _ _).mpr (h15a s t) u
    | eq15b p s t =>
      have h := h15b s t; rw [storagePrevSoc_def] at h; rw [powerb_eq15b]
      by_cases ht : 0 < t.val <;> simp only [ht, ↓reduceIte] at h ⊢ <;>
        (refine (bool_sgn_le_iff _ _).mpr ?_ p; rw [h]; ring)
    | nonneg15c c s t =>
      cases c <;> rw [powerb_nonneg15c] <;> [exact (h15c s t).2; exact (h15c s t).1]
    | unit15d u c s t =>
      cases c <;> [exact (bool_bnd_le_iff 0 1 _).mpr (h15d s t).2 u;
        exact (bool_bnd_le_iff 0 1 _).mpr (h15d s t).1 u]
    | bnd15e u s t =>
      have h := h15e s t; rw [powerb_bnd15e]
      cases u <;> simp only [powerProjμch_apply, Bool.false_eq_true, ↓reduceIte] <;> linarith
    | bnd15f u s t =>
      have h := h15f s t; rw [powerb_bnd15f]
      cases u <;> simp only [powerProjμdch_apply, Bool.false_eq_true, ↓reduceIte] <;> linarith
    | ub15g s t =>
      have := h15g s t; rw [powerb_ub15g]; simp only [powerProjμch_apply, powerProjμdch_apply]
      linarith

/-- Equivalence specialized to `powerY'OfIntraDay z Pfl`. -/
theorem isPowerThirdLevelPrimalFeasible_powerY'OfIntraDay_iff_lpFeasible
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (z : IntraDaySchedule N_G N_DG N_S L B nT) :
    IsPowerThirdLevelPrimalFeasible
        (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
        (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
        (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
          socInit PG Pfl) (Function.uncurry PdgMax) (powerY'OfIntraDay z Pfl)
        (Function.uncurry z.Pdg) ↔
      z.LPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
        PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin PchMax
        PdchMin PdchMax := by
  rw [isPowerThirdLevelPrimalFeasible_power_iff_lpFeasible hReact hE,
    intraDayOfPowerY'_powerY'OfIntraDay]

/-- Equivalence between third-level feasibility with binary $\mu$ and
`IntraDaySchedule.Feasible`. -/
theorem isPowerThirdLevelPrimalFeasible_power_and_binary_iff
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ) :
    (IsPowerThirdLevelPrimalFeasible
        (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
        (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
        (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
          socInit PG Pfl) (Function.uncurry PdgMax) y' Pdg ∧
      ∀ st : N_S × Fin nT, IsBinary (y' (powerProjμch st)) ∧ IsBinary (y' (powerProjμdch st))) ↔
      (intraDayOfPowerY' Pfl y' Pdg).Feasible rootBus genBus dgBus storageBus src dst reactance
        sMax Pd PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax
        socInit E ΔT PchMin PchMax PdchMin PdchMax := by
  rw [isPowerThirdLevelPrimalFeasible_power_iff_lpFeasible hReact hE, IntraDaySchedule.feasible_iff,
    IntraDaySchedule.lpFeasible_iff, isIntraDayFeasible_iff_lpFeasible_and_binary]
  exact and_congr_right fun _ ↦ Prod.forall

/-- Exact equivalence for the binary-fixed third-level power-system LP. -/
theorem isPowerThirdLevelFixedBinary_iff_intraDay
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    {μStar : PowerBinVar N_S nT → ℝ} (hBin : IsBinaryVec μStar)
    (y' : PowerY' N_G N_DG N_S L B nT → ℝ) (Pdg : N_DG × Fin nT → ℝ) :
    IsPowerThirdLevelPrimalFeasible (Matrix.fromRows (powerA' rootBus genBus storageBus src dst
        reactance E ΔT PchMin PchMax PdchMin PdchMax)
        (binaryFixingMatrix (PowerContVar N_G N_DG N_S L B nT) (PowerBinVar N_S nT)))
        (Matrix.fromRows (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
          (0 : Matrix (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT) (N_DG × Fin nT) ℝ))
        (Sum.elim (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax
          socMin socMax socInit PG Pfl) (binaryFixingRhs μStar)) (Function.uncurry PdgMax) y' Pdg ↔
      (intraDayOfPowerY' Pfl y' Pdg).Feasible rootBus genBus dgBus storageBus src dst reactance
        sMax Pd PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax
        socInit E ΔT PchMin PchMax PdchMin PdchMax ∧ y' ∘ Sum.inr = μStar := by
  rw [isPowerThirdLevelPrimalFeasible_iff, Sum.forall]
  have hInl : ∀ r, (Matrix.fromRows (powerA' rootBus genBus storageBus src dst reactance E ΔT
      PchMin PchMax PdchMin PdchMax) (binaryFixingMatrix (PowerContVar N_G N_DG N_S L B nT)
      (PowerBinVar N_S nT)) *ᵥ y' + Matrix.fromRows (poweraDG (L := L) (N_G := N_G) (N_S := N_S)
      dgBus) (0 : Matrix (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT) (N_DG × Fin nT) ℝ) *ᵥ Pdg)
      (Sum.inl r) = (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax
      PdchMin PdchMax *ᵥ y' + poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus *ᵥ Pdg) r := by
    intro r; simp [Matrix.fromRows_mulVec]
  have hInr : ∀ i, (Matrix.fromRows (powerA' rootBus genBus storageBus src dst reactance E ΔT
      PchMin PchMax PdchMin PdchMax) (binaryFixingMatrix (PowerContVar N_G N_DG N_S L B nT)
      (PowerBinVar N_S nT)) *ᵥ y' + Matrix.fromRows (poweraDG (L := L) (N_G := N_G) (N_S := N_S)
      dgBus) (0 : Matrix (PowerBinVar N_S nT ⊕ PowerBinVar N_S nT) (N_DG × Fin nT) ℝ) *ᵥ Pdg)
      (Sum.inr i) = (binaryFixingMatrix (PowerContVar N_G N_DG N_S L B nT)
      (PowerBinVar N_S nT) *ᵥ y') i := by
    intro i; simp [Matrix.fromRows_mulVec, Matrix.zero_mulVec]
  simp only [Sum.elim_inl, Sum.elim_inr, hInl, hInr]
  have hFix : (∀ i : PowerBinVar N_S nT ⊕ PowerBinVar N_S nT, binaryFixingRhs μStar i ≤
      (binaryFixingMatrix (PowerContVar N_G N_DG N_S L B nT) (PowerBinVar N_S nT) *ᵥ y') i) ↔
      y' ∘ Sum.inr = μStar := by
    rw [← isUnrestrictedIneqPrimalFeasible_iff (A := binaryFixingMatrix _ _),
      isUnrestrictedIneqPrimalFeasible_binaryFixing_iff]
  rw [hFix, and_right_comm, ← isPowerThirdLevelPrimalFeasible_iff,
    ← isPowerThirdLevelPrimalFeasible_power_and_binary_iff hReact hE]
  refine ⟨fun ⟨hP, hEq⟩ ↦ ⟨⟨hP, fun st ↦ ?_⟩, hEq⟩, fun ⟨⟨hP, _⟩, hEq⟩ ↦ ⟨hP, hEq⟩⟩
  have hB := isBinaryVec_iff.mp hBin
  have hCh : y' (powerProjμch st) = μStar (Sum.inl st) := congrFun hEq (Sum.inl st)
  have hDch : y' (powerProjμdch st) = μStar (Sum.inr st) := congrFun hEq (Sum.inr st)
  exact ⟨hCh ▸ hB (Sum.inl st), hDch ▸ hB (Sum.inr st)⟩

end Equivalences

section RootBusDualBounds

variable {B L N_G N_DG N_S : Type*} {nT : ℕ}
variable [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S]
variable [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG] [DecidableEq N_S]
variable {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
variable {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
variable {PG PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ}
variable {Pforecast PdgMin PdgMax : N_DG → Fin nT → ℝ}
variable {socMin socMax : N_S → Fin nT → ℝ} {socInit : N_S → ℝ} {E : N_S → ℝ} {ΔT : ℝ}
variable {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
variable {rPlus rMinus : N_G → Fin nT → ℝ} {psl : Fin nT → ℝ} {fPlus fMinus : N_DG → ℝ}

private lemma sum_eq_ite_mul {α : Type*} [Fintype α] [DecidableEq α] (a : α) (c : ℝ)
    (v : α → ℝ) : (∑ x : α, (if a = x then c else 0) * v x) = c * v a := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_ite_eq_mul_rev {α : Type*} [Fintype α] [DecidableEq α] (a : α) (c : ℝ)
    (v : α → ℝ) : (∑ x : α, (if x = a then c else 0) * v x) = c * v a := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_eq_and_ite_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a : α) (b : β) (c : ℝ) (v : α → β → ℝ) :
    (∑ x : α, ∑ y : β, (if a = x ∧ b = y then c else 0) * v x y) = c * v a b := by
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx.symm])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp only [true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_bool_sgn_eq_ite_mul (f : Bool → Fin nT → ℝ) (t : Fin nT) :
    (∑ p : Bool, ∑ t' : Fin nT,
      (if t = t' then (if p then (1 : ℝ) else -1) else 0) * f p t') =
      f true t - f false t := by
  rw [Fintype.sum_bool, sum_eq_ite_mul, sum_eq_ite_mul]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  ring

private lemma sum_bool_neg_sgn_eq_and_ite_mul {α : Type*} [Fintype α] [DecidableEq α]
    (f : Bool → α → Fin nT → ℝ) (i : α) (t : Fin nT) :
    (∑ p : Bool, ∑ i' : α, ∑ t' : Fin nT,
      (if i = i' ∧ t = t' then -(if p then (1 : ℝ) else -1) else 0) * f p i' t') =
      -(f true i t - f false i t) := by
  rw [Fintype.sum_bool, sum_eq_and_ite_mul, sum_eq_and_ite_mul]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private lemma powerA'_transpose_mulVec_dgWindow
    (α : PowerRow B L N_G N_DG N_S nT → ℝ)
    (col : PowerY' N_G N_DG N_S L B nT)
    (hCol : (∃ t, col = .inl (.deltaPsl t)) ∨ (∃ i t, col = .inl (.pdgPlus i t)) ∨
      (∃ i t, col = .inl (.pdgMinus i t))) :
    ((powerA' rootBus genBus storageBus src dst reactance E ΔT
        PchMin PchMax PdchMin PdchMax)ᵀ *ᵥ α) col =
      (∑ p, ∑ i, ∑ t, powerA' rootBus genBus storageBus src dst reactance E ΔT
          PchMin PchMax PdchMin PdchMax (.eq11c p i t) col * α (.eq11c p i t)) +
        (∑ p, ∑ t, powerA' rootBus genBus storageBus src dst reactance E ΔT
          PchMin PchMax PdchMin PdchMax (.eq11e p t) col * α (.eq11e p t)) +
        (∑ i, ∑ t, powerA' rootBus genBus storageBus src dst reactance E ΔT
          PchMin PchMax PdchMin PdchMax (.lb12c i t) col * α (.lb12c i t)) +
        (∑ i, ∑ t, powerA' rootBus genBus storageBus src dst reactance E ΔT
          PchMin PchMax PdchMin PdchMax (.ub12d i t) col * α (.ub12d i t)) +
        (∑ p, ∑ k, ∑ t, powerA' rootBus genBus storageBus src dst reactance E ΔT
          PchMin PchMax PdchMin PdchMax (.eq13ab p k t) col * α (.eq13ab p k t)) := by
  rw [mulVec, dotProduct]
  simp_rw [Matrix.transpose_apply]
  rw [sum_powerRow]
  rcases hCol with ⟨t₀, rfl⟩ | ⟨i₀, t₀, rfl⟩ | ⟨i₀, t₀, rfl⟩ <;>
    simp only [powerA'_eq11a, powerA'_bnd11b, powerA'_lb11d, powerA'_bnd12a, powerA'_bnd12b,
      powerA'_eq13c, powerA'_bnd14a, powerA'_bnd15a, powerA'_eq15b, powerA'_nonneg15c,
      powerA'_unit15d, powerA'_bnd15e, powerA'_bnd15f, powerA'_ub15g, ite_self, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]

private lemma powerA'_transpose_mulVec_deltaPsl
    (α : PowerRow B L N_G N_DG N_S nT → ℝ) (t : Fin nT) :
    ((powerA' rootBus genBus storageBus src dst reactance E ΔT
        PchMin PchMax PdchMin PdchMax)ᵀ *ᵥ α) (.inl (.deltaPsl t)) =
      (α (.eq11e true t) - α (.eq11e false t)) +
        (α (.eq13ab true rootBus t) - α (.eq13ab false rootBus t)) := by
  rw [powerA'_transpose_mulVec_dgWindow _ _ (Or.inl ⟨t, rfl⟩)]
  simp only [powerA'_eq11c, powerA'_eq11e, powerA'_lb12c, powerA'_ub12d, powerA'_eq13ab,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have h13ab : (∑ p : Bool, ∑ k : B, ∑ t' : Fin nT,
      (if t = t' then (if k = rootBus then (if p then (1 : ℝ) else -1) else 0) else 0) *
        α (.eq13ab p k t')) =
      α (.eq13ab true rootBus t) - α (.eq13ab false rootBus t) := by
    have hIn : ∀ (p : Bool) (k : B), (∑ t' : Fin nT,
        (if t = t' then (if k = rootBus then (if p then (1 : ℝ) else -1) else 0) else 0) *
          α (.eq13ab p k t')) =
        (if k = rootBus then (if p then (1 : ℝ) else -1) else 0) * α (.eq13ab p k t) :=
      fun p k ↦ sum_eq_ite_mul t _ _
    simp_rw [hIn, sum_ite_eq_mul_rev]
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    ring
  rw [sum_bool_sgn_eq_ite_mul (fun p t' ↦ α (.eq11e p t')), h13ab]

private lemma powerA'_transpose_mulVec_pdgPlus
    (α : PowerRow B L N_G N_DG N_S nT → ℝ) (i : N_DG) (t : Fin nT) :
    ((powerA' rootBus genBus storageBus src dst reactance E ΔT
        PchMin PchMax PdchMin PdchMax)ᵀ *ᵥ α) (.inl (.pdgPlus i t)) =
      -(α (.eq11c true i t) - α (.eq11c false i t)) +
        (α (.eq11e true t) - α (.eq11e false t)) + α (.lb12c i t) := by
  rw [powerA'_transpose_mulVec_dgWindow _ _ (Or.inr (Or.inl ⟨i, t, rfl⟩))]
  simp only [powerA'_eq11c, powerA'_eq11e, powerA'_lb12c, powerA'_ub12d, powerA'_eq13ab,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [sum_bool_neg_sgn_eq_and_ite_mul (fun p i' t' ↦ α (.eq11c p i' t')),
    sum_bool_sgn_eq_ite_mul (fun p t' ↦ α (.eq11e p t')), sum_eq_and_ite_mul, one_mul]

private lemma powerA'_transpose_mulVec_pdgMinus
    (α : PowerRow B L N_G N_DG N_S nT → ℝ) (i : N_DG) (t : Fin nT) :
    ((powerA' rootBus genBus storageBus src dst reactance E ΔT
        PchMin PchMax PdchMin PdchMax)ᵀ *ᵥ α) (.inl (.pdgMinus i t)) =
      -(α (.eq11c true i t) - α (.eq11c false i t)) +
        (α (.eq11e true t) - α (.eq11e false t)) - α (.ub12d i t) := by
  rw [powerA'_transpose_mulVec_dgWindow _ _ (Or.inr (Or.inr ⟨i, t, rfl⟩))]
  simp only [powerA'_eq11c, powerA'_eq11e, powerA'_lb12c, powerA'_ub12d, powerA'_eq13ab,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [sum_bool_neg_sgn_eq_and_ite_mul (fun p i' t' ↦ α (.eq11c p i' t')),
    sum_bool_sgn_eq_ite_mul (fun p t' ↦ α (.eq11e p t')), sum_eq_and_ite_mul, neg_one_mul]
  ring

omit [DecidableEq L] [DecidableEq N_G] [DecidableEq N_S] in
private lemma poweraDG_transpose_mulVec
    (α : PowerRow B L N_G N_DG N_S nT → ℝ) (i : N_DG) (t : Fin nT) :
    ((poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)ᵀ *ᵥ α) (i, t) =
      (α (.eq11c true i t) - α (.eq11c false i t)) + α (.lb11d i t) +
        (α (.eq13ab true (dgBus i) t) - α (.eq13ab false (dgBus i) t)) := by
  have hAdj : ((poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)ᵀ *ᵥ α) (i, t) =
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus *ᵥ Pi.single (i, t) (1 : ℝ)) ⬝ᵥ α := by
    calc
      ((poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)ᵀ *ᵥ α) (i, t)
          = Pi.single (i, t) (1 : ℝ) ⬝ᵥ
              ((poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)ᵀ *ᵥ α) := by
            simp only [single_dotProduct, one_mul]
      _ = (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus *ᵥ Pi.single (i, t) (1 : ℝ)) ⬝ᵥ
            α := by
            rw [dotProduct_mulVec, vecMul_transpose]
  rw [hAdj, dotProduct, sum_powerRow]
  simp_rw [poweraDG_mulVec]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, Prod.mk.injEq]
  have h11c : (∑ p : Bool, ∑ i' : N_DG, ∑ t' : Fin nT,
      ((if p then (1 : ℝ) else -1) * if i' = i ∧ t' = t then 1 else 0) * α (.eq11c p i' t')) =
      α (.eq11c true i t) - α (.eq11c false i t) := by
    have hIn : ∀ p : Bool, (∑ i' : N_DG, ∑ t' : Fin nT,
        ((if p then (1 : ℝ) else -1) * if i' = i ∧ t' = t then 1 else 0) * α (.eq11c p i' t')) =
        (if p then (1 : ℝ) else -1) * α (.eq11c p i t) := by
      intro p
      rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [hi])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single t (fun t' _ ht ↦ by simp [ht])
        (fun ht ↦ absurd (Finset.mem_univ t) ht)]
      simp only [true_and, ↓reduceIte, mul_one]
    simp_rw [hIn, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    ring
  have h11d : (∑ i' : N_DG, ∑ t' : Fin nT,
      (if i' = i ∧ t' = t then (1 : ℝ) else 0) * α (.lb11d i' t')) = α (.lb11d i t) := by
    rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [hi])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [Finset.sum_eq_single t (fun t' _ ht ↦ by simp [ht])
      (fun ht ↦ absurd (Finset.mem_univ t) ht)]
    simp only [true_and, ↓reduceIte, one_mul]
  have h13ab : (∑ p : Bool, ∑ k : B, ∑ t' : Fin nT,
      ((if p then (1 : ℝ) else -1) * ∑ i' : N_DG,
        if dgBus i' = k then if i' = i ∧ t' = t then (1 : ℝ) else 0 else 0) *
        α (.eq13ab p k t')) =
      α (.eq13ab true (dgBus i) t) - α (.eq13ab false (dgBus i) t) := by
    have hSum : ∀ (k : B) (t' : Fin nT), (∑ i' : N_DG,
        if dgBus i' = k then if i' = i ∧ t' = t then (1 : ℝ) else 0 else 0) =
        if dgBus i = k ∧ t' = t then 1 else 0 := by
      intro k t'
      rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [hi])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      by_cases hk : dgBus i = k <;> by_cases ht : t' = t <;> simp [hk, ht]
    simp_rw [hSum]
    have hIn : ∀ p : Bool, (∑ k : B, ∑ t' : Fin nT,
        ((if p then (1 : ℝ) else -1) * if dgBus i = k ∧ t' = t then 1 else 0) *
          α (.eq13ab p k t')) =
        (if p then (1 : ℝ) else -1) * α (.eq13ab p (dgBus i) t) := by
      intro p
      rw [Finset.sum_eq_single (dgBus i) (fun k _ hk ↦ by simp [hk.symm])
        (fun hk ↦ absurd (Finset.mem_univ (dgBus i)) hk)]
      rw [Finset.sum_eq_single t (fun t' _ ht ↦ by simp [ht])
        (fun ht ↦ absurd (Finset.mem_univ t) ht)]
      simp only [true_and, ↓reduceIte, mul_one]
    simp_rw [hIn, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    ring
  rw [h11c, h11d, h13ab]

private lemma dual_col_deltaPsl_eq {α : PowerRow B L N_G N_DG N_S nT → ℝ}
    {βDG : N_DG × Fin nT → ℝ}
    (hDual : IsPowerThirdLevelDualFeasible
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
      (powerc rPlus rMinus psl fPlus fMinus) α βDG) (t : Fin nT) :
    (α (.eq11e true t) - α (.eq11e false t)) +
        (α (.eq13ab true rootBus t) - α (.eq13ab false rootBus t)) = psl t := by
  have h := congrFun ((isPowerThirdLevelDualFeasible_iff.mp hDual).1) (.inl (.deltaPsl t))
  rw [powerA'_transpose_mulVec_deltaPsl] at h
  exact h

private lemma dual_col_pdgPlus_eq {α : PowerRow B L N_G N_DG N_S nT → ℝ}
    {βDG : N_DG × Fin nT → ℝ}
    (hDual : IsPowerThirdLevelDualFeasible
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
      (powerc rPlus rMinus psl fPlus fMinus) α βDG) (i : N_DG) (t : Fin nT) :
    -(α (.eq11c true i t) - α (.eq11c false i t)) +
        (α (.eq11e true t) - α (.eq11e false t)) + α (.lb12c i t) = fPlus i := by
  have h := congrFun ((isPowerThirdLevelDualFeasible_iff.mp hDual).1) (.inl (.pdgPlus i t))
  rw [powerA'_transpose_mulVec_pdgPlus] at h
  exact h

private lemma dual_col_pdgMinus_eq {α : PowerRow B L N_G N_DG N_S nT → ℝ}
    {βDG : N_DG × Fin nT → ℝ}
    (hDual : IsPowerThirdLevelDualFeasible
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
      (powerc rPlus rMinus psl fPlus fMinus) α βDG) (i : N_DG) (t : Fin nT) :
    -(α (.eq11c true i t) - α (.eq11c false i t)) +
        (α (.eq11e true t) - α (.eq11e false t)) - α (.ub12d i t) = fMinus i := by
  have h := congrFun ((isPowerThirdLevelDualFeasible_iff.mp hDual).1) (.inl (.pdgMinus i t))
  rw [powerA'_transpose_mulVec_pdgMinus] at h
  exact h

private lemma dual_col_aDG_eq {α : PowerRow B L N_G N_DG N_S nT → ℝ}
    {βDG : N_DG × Fin nT → ℝ}
    (hDual : IsPowerThirdLevelDualFeasible
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
      (powerc rPlus rMinus psl fPlus fMinus) α βDG) (i : N_DG) (t : Fin nT) :
    (α (.eq11c true i t) - α (.eq11c false i t)) + α (.lb11d i t) +
        (α (.eq13ab true (dgBus i) t) - α (.eq13ab false (dgBus i) t)) = βDG (i, t) := by
  have h := (isPowerThirdLevelDualFeasible_iff.mp hDual).2.1 (i, t)
  rw [poweraDG_transpose_mulVec] at h
  linarith

/-- Direct Section 3 Lemma 1 lower bound on the concrete third-level dual LP (17): if
distributed generator `i` is located at the root bus (`dgBus i = rootBus`), every dual-feasible
solution `(α, βDG)` satisfies `powerBetaLowerBound psl fPlus i t ≤ βDG (i, t)`. -/
theorem powerThirdLevelDual_rootBus_lowerBound
    {α : PowerRow B L N_G N_DG N_S nT → ℝ} {βDG : N_DG × Fin nT → ℝ}
    (i : N_DG) (t : Fin nT) (hdg : dgBus i = rootBus)
    (hDual : IsPowerThirdLevelDualFeasible
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
      (powerc rPlus rMinus psl fPlus fMinus) α βDG) :
    powerBetaLowerBound psl fPlus i t ≤ βDG (i, t) := by
  have h1 := dual_col_deltaPsl_eq hDual t
  have h2 := dual_col_pdgPlus_eq hDual i t
  have h3 := dual_col_aDG_eq hDual i t
  rw [hdg] at h3
  have hα := (isPowerThirdLevelDualFeasible_iff.mp hDual).2.2.1
  rw [powerBetaLowerBound_apply]
  linarith [hα (.lb11d i t), hα (.lb12c i t)]

/-- Repaired Section 3 Lemma 1 directly on the concrete third-level primal/dual LPs (16)–(17):
if distributed generator `i` is at the root bus (`dgBus i = rootBus`), `PdgMin i t < PdgMax i t`,
`0 ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t`, `(y', Pdg)` is primal-feasible (16),
`(α, βDG)` is dual-feasible (17), and zero duality gap holds, then `(α, βDG)` is dual optimal and
satisfies both Lemma 1 bounds `powerBetaLowerBound ... ≤ βDG (i, t) ≤ powerBetaUpperBound ...`. -/
theorem powerThirdLevelDual_rootBus_bounds_of_zeroGap
    {y' : PowerY' N_G N_DG N_S L B nT → ℝ} {Pdg : N_DG × Fin nT → ℝ}
    {α : PowerRow B L N_G N_DG N_S nT → ℝ} {βDG : N_DG × Fin nT → ℝ}
    (i : N_DG) (t : Fin nT) (hdg : dgBus i = rootBus)
    (hPdgBnd : PdgMin i t < PdgMax i t)
    (hBetaUbNonneg : 0 ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t)
    (hy : IsPowerThirdLevelPrimalFeasible
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
      (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
        socInit PG Pfl) (Function.uncurry PdgMax) y' Pdg)
    (hαβ : IsPowerThirdLevelDualFeasible
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
      (powerc rPlus rMinus psl fPlus fMinus) α βDG)
    (hGap : powerc rPlus rMinus psl fPlus fMinus ⬝ᵥ y' ≤
      powerThirdLevelDualObj
        (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
          socInit PG Pfl) (Function.uncurry PdgMax) α βDG) :
    IsPowerThirdLevelDualOptimal
        (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
        (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus)
        (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
          socInit PG Pfl)
        (powerc rPlus rMinus psl fPlus fMinus) (Function.uncurry PdgMax) α βDG ∧
      powerBetaLowerBound psl fPlus i t ≤ βDG (i, t) ∧
      βDG (i, t) ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t := by
  refine ⟨?_, powerThirdLevelDual_rootBus_lowerBound i t hdg hαβ, ?_⟩
  · rw [isPowerThirdLevelDualOptimal_iff]
    refine ⟨hαβ, fun α' βDG' hFeas' ↦ ?_⟩
    exact le_trans (powerThirdLevel_weak_duality hy hFeas') hGap
  · have hβNonneg := (isPowerThirdLevelDualFeasible_iff.mp hαβ).2.2.2 (i, t)
    rcases eq_or_lt_of_le hβNonneg with hβZero | hβPos
    · rw [← hβZero]; exact hBetaUbNonneg
    · obtain ⟨hCSRow, hCSCol⟩ := powerThirdLevel_complementary_slackness hy hαβ hGap
      have hCol := hCSCol (i, t)
      simp only [Function.uncurry_apply_pair] at hCol
      have hPdgEq : Pdg (i, t) = PdgMax i t := by
        rcases mul_eq_zero.mp hCol with h0 | h0
        · exact absurd h0 hβPos.ne'
        · linarith
      have hRow := hCSRow (.lb11d i t)
      rw [powerA'_mulVec_add_poweraDG_mulVec] at hRow
      dsimp only at hRow
      have hb11d : powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax
          socMin socMax socInit PG Pfl (.lb11d i t) = PdgMin i t := rfl
      rw [hb11d, hPdgEq] at hRow
      have hα11d : α (.lb11d i t) = 0 := by
        rcases mul_eq_zero.mp hRow with h0 | h0
        · exact h0
        · linarith
      have h1 := dual_col_deltaPsl_eq hαβ t
      have h2 := dual_col_pdgMinus_eq hαβ i t
      have h3 := dual_col_aDG_eq hαβ i t
      rw [hdg, hα11d] at h3
      have hα12d := (isPowerThirdLevelDualFeasible_iff.mp hαβ).2.2.1 (.ub12d i t)
      have hBetaLe : βDG (i, t) ≤ psl t - fMinus i := by linarith
      exact le_trans hBetaLe (le_trans (sub_le_sub_left (min_le_right _ _) _)
        (psl_sub_min_le_powerBetaUpperBound rPlus rMinus psl fPlus fMinus i t))

end RootBusDualBounds

end Papers.arxiv_2302_13962
