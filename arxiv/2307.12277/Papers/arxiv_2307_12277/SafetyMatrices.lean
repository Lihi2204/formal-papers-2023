module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kin Cheong Sou, Henrik Sandberg, "Resilient
   Scheduling of Control Software Updates in Radial Power Distribution Systems",
   arXiv:2307.12277 (v1), https://arxiv.org/abs/2307.12277v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2307_12277.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Safety Bound Vectors and Stacked Constraint Matrices

Defines the affine nodal, branch-current, and bus-voltage sensitivity vectors and matrices
(`sStarVec`, `sNomVec`, `iub1Vec`, `iub1Mat`, `iub2Vec`, `iub2Mat`, `impedanceMagMat`, `vNomVec`,
`vubMat`, `vlbTildeMat`, `vlbMat`), the stacked nonlinear DistFlow rollout constraint pair
`(hbMat, hbVec)`, and the linearized DistFlow baseline pair `(ldfHbMat, ldfHbVec)` from Kin Cheong
Sou and Henrik Sandberg, *Resilient Scheduling of Control Software Updates in Radial Power
Distribution Systems* (`arXiv:2307.12277v1`), under standard Lean axioms.

## Source correspondence

- `\label{sec:l_UB}`,
  `\label{eqn:WI_iub2}` (`main.tex` L338–444): `sStarVec`, `sNomVec`, `sNomVec_le_sStarVec`,
  `iub1Vec`, `iub1Mat`, `iub2Vec`, and `iub2Mat`.
- `\label{sec:v_UB}`, `\label{eqn:vub_vW}` (`main.tex` L479–497):
  `impedanceMagMat`, `vNomVec`, and `vubMat`.
- `\label{sec:v_LB}`, `\label{eqn:vlb_W}` (`main.tex` L542–546): `vlbTildeMat` and `vlbMat`.
- `\label{sec:formulation}`, `\label{eqn:Hb}` (`main.tex` L568–577): `hbRowEquiv`, `hbMat`,
  `hbVec`, and `hbMat_mulVec_le_hbVec_iff`.
- `\label{subsec:CIGRE_HL}`, `\label{opt:bin_packing_LDF}` (`main.tex` L724–740): `ldfHbMat`,
  `ldfHbVec`, and `ldfHbMat_mulVec_le_ldfHbVec_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix Optimization

/-- Worst-case nodal apparent-power magnitude vector `|s★|`. -/
noncomputable def sStarVec {N : ℕ} (pL qL C : Fin N → ℝ) (m : Fin N) : ℝ :=
  halfDiskMaxVal (pL m) (qL m) (C m)

/-- Evaluation of `sStarVec`. -/
@[simp]
theorem sStarVec_apply {N : ℕ} (pL qL C : Fin N → ℝ) (m : Fin N) :
    sStarVec pL qL C m = halfDiskMaxVal (pL m) (qL m) (C m) := by rfl

/-- Nominal nodal apparent-power magnitude vector `|s^{nom}|`. -/
noncomputable def sNomVec {N : ℕ} (pL qL pGNom qGNom : Fin N → ℝ) (m : Fin N) : ℝ :=
  ‖((pGNom m - pL m : ℝ) : ℂ) + Complex.I * ((qGNom m - qL m : ℝ) : ℂ)‖

/-- Evaluation of `sNomVec`. -/
@[simp]
theorem sNomVec_apply {N : ℕ} (pL qL pGNom qGNom : Fin N → ℝ) (m : Fin N) :
    sNomVec pL qL pGNom qGNom m =
      ‖((pGNom m - pL m : ℝ) : ℂ) + Complex.I * ((qGNom m - qL m : ℝ) : ℂ)‖ := by rfl

/-- Whenever nominal generation is inverter-feasible, `sNomVec m ≤ sStarVec m`. -/
theorem sNomVec_le_sStarVec {N : ℕ} {pL qL pGNom qGNom C : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom) (m : Fin N) :
    sNomVec pL qL pGNom qGNom m ≤ sStarVec pL qL C m := by
  rw [sNomVec_apply, sStarVec_apply]
  have hneg : ‖((pGNom m - pL m : ℝ) : ℂ) + Complex.I * ((qGNom m - qL m : ℝ) : ℂ)‖ =
      ‖((pL m : ℂ) + Complex.I * (qL m : ℂ)) - ((pGNom m : ℂ) + Complex.I * (qGNom m : ℂ))‖ := by
    rw [← norm_neg]; congr 1; push_cast; ring
  rw [hneg]
  exact le_halfDiskMaxVal (hnom.mem_halfDisk m)

/-- Baseline vector `I^{iub1} := D ((v̂^L)⁻¹ ⊙ |s^{nom}|)` of `\eqref{eqn:iub_lin}`. -/
noncomputable def iub1Vec {N : ℕ} (T : RadialTreeTopology N)
    (vHatL pL qL pGNom qGNom : Fin N → ℝ) : Fin N → ℝ :=
  T.descendantMatrix *ᵥ fun m ↦ (vHatL m)⁻¹ * sNomVec pL qL pGNom qGNom m

/-- Unfolding of `iub1Vec`. -/
theorem iub1Vec_def {N : ℕ} (T : RadialTreeTopology N)
    (vHatL pL qL pGNom qGNom : Fin N → ℝ) :
    iub1Vec T vHatL pL qL pGNom qGNom =
      T.descendantMatrix *ᵥ fun m ↦ (vHatL m)⁻¹ * sNomVec pL qL pGNom qGNom m := by rfl

/-- Sensitivity matrix `W^{iub1} := D diag((v̂^L)⁻¹ ⊙ (|s★| - |s^{nom}|))` of
`\eqref{eqn:iub_lin}`. -/
noncomputable def iub1Mat {N : ℕ} (T : RadialTreeTopology N)
    (vHatL pL qL pGNom qGNom C : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  T.descendantMatrix * Matrix.diagonal fun m ↦
    (vHatL m)⁻¹ * (sStarVec pL qL C m - sNomVec pL qL pGNom qGNom m)

/-- Unfolding of `iub1Mat`. -/
theorem iub1Mat_def {N : ℕ} (T : RadialTreeTopology N)
    (vHatL pL qL pGNom qGNom C : Fin N → ℝ) :
    iub1Mat T vHatL pL qL pGNom qGNom C =
      T.descendantMatrix * Matrix.diagonal fun m ↦
        (vHatL m)⁻¹ * (sStarVec pL qL C m - sNomVec pL qL pGNom qGNom m) := by rfl

/-- Entrywise evaluation of `iub1Mat`. -/
@[simp]
theorem iub1Mat_apply {N : ℕ} (T : RadialTreeTopology N)
    (vHatL pL qL pGNom qGNom C : Fin N → ℝ) (n m : Fin N) :
    iub1Mat T vHatL pL qL pGNom qGNom C n m =
      T.descendantMatrix n m *
        ((vHatL m)⁻¹ * (sStarVec pL qL C m - sNomVec pL qL pGNom qGNom m)) := by
  simp [iub1Mat]

/-- Kronecker baseline vector `I^{iub2}` of `\eqref{eqn:WI_iub2}`, indexed by
`Fin N'' × (Fin N' × Fin N)`. -/
noncomputable def iub2Vec {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom : Fin N → ℝ) :
    Fin N'' × (Fin N' × Fin N) → ℝ :=
  let iub1 := iub1Vec T vHatL pL qL pGNom qGNom
  let pTerm : Fin N → ℝ := fun n ↦ (vHatL n)⁻¹ * (T.descendantMatrix *ᵥ (pL - pGNom)) n
  let qTerm : Fin N → ℝ := fun n ↦ (vHatL n)⁻¹ * (T.descendantMatrix *ᵥ (qL - qGNom)) n
  let rLoss : Fin N → ℝ := fun n ↦
    (vHatL n)⁻¹ * (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m)) *ᵥ iub1) n
  let xLoss : Fin N → ℝ := fun n ↦
    (vHatL n)⁻¹ * (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m)) *ᵥ iub1) n
  kroneckerVec (fun _ : Fin N'' ↦ (1 : ℝ))
      (kroneckerVec (polyCosVec N') pTerm + kroneckerVec (polySinVec N') qTerm) +
    kroneckerVec (polyCosVec N'') (kroneckerVec (fun _ : Fin N' ↦ (1 : ℝ)) rLoss) +
    kroneckerVec (polySinVec N'') (kroneckerVec (fun _ : Fin N' ↦ (1 : ℝ)) xLoss)

/-- Coordinate evaluation of `iub2Vec`. -/
@[simp]
theorem iub2Vec_apply {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom : Fin N → ℝ)
    (k'' : Fin N'') (k' : Fin N') (n : Fin N) :
    iub2Vec N' N'' T r x vHatL iHatU pL qL pGNom qGNom (k'', (k', n)) =
      (polyCosVec N' k' * ((vHatL n)⁻¹ * (T.descendantMatrix *ᵥ (pL - pGNom)) n) +
        polySinVec N' k' * ((vHatL n)⁻¹ * (T.descendantMatrix *ᵥ (qL - qGNom)) n)) +
      polyCosVec N'' k'' * ((vHatL n)⁻¹ *
        (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m)) *ᵥ
          iub1Vec T vHatL pL qL pGNom qGNom) n) +
      polySinVec N'' k'' * ((vHatL n)⁻¹ *
        (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m)) *ᵥ
          iub1Vec T vHatL pL qL pGNom qGNom) n) := by
  simp [iub2Vec]

/-- Kronecker sensitivity matrix `W^{iub2}` of `\eqref{eqn:WI_iub2}`, with rows
`Fin N'' × (Fin N' × Fin N)` and columns `Fin N`. -/
noncomputable def iub2Mat {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ) :
    Matrix (Fin N'' × (Fin N' × Fin N)) (Fin N) ℝ :=
  let dvInv := Matrix.diagonal fun n ↦ (vHatL n)⁻¹
  let w1 := iub1Mat T vHatL pL qL pGNom qGNom C
  let mP := dvInv * T.descendantMatrix * Matrix.diagonal pGNom
  let mQ := dvInv * T.descendantMatrix * Matrix.diagonal qGNom
  let mC := dvInv * T.descendantMatrix * Matrix.diagonal C
  let mR := dvInv * (T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m) * w1
  let mX := dvInv * (T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m) * w1
  kroneckerColMat (fun _ : Fin N'' ↦ (1 : ℝ))
      (kroneckerColMat (polyCosVec N') mP + kroneckerColMat (polySinVec N') mQ +
        kroneckerColMat (fun _ : Fin N' ↦ (1 : ℝ)) mC) +
    kroneckerColMat (polyCosVec N'') (kroneckerColMat (fun _ : Fin N' ↦ (1 : ℝ)) mR) +
    kroneckerColMat (polySinVec N'') (kroneckerColMat (fun _ : Fin N' ↦ (1 : ℝ)) mX)

/-- Entrywise evaluation of `iub2Mat`. -/
@[simp]
theorem iub2Mat_apply {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ)
    (k'' : Fin N'') (k' : Fin N') (n i : Fin N) :
    iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C (k'', (k', n)) i =
      (polyCosVec N' k' * ((Matrix.diagonal (fun m ↦ (vHatL m)⁻¹) *
            T.descendantMatrix * Matrix.diagonal pGNom) n i) +
        polySinVec N' k' * ((Matrix.diagonal (fun m ↦ (vHatL m)⁻¹) *
            T.descendantMatrix * Matrix.diagonal qGNom) n i) +
        (Matrix.diagonal (fun m ↦ (vHatL m)⁻¹) *
            T.descendantMatrix * Matrix.diagonal C) n i) +
      polyCosVec N'' k'' * ((Matrix.diagonal (fun m ↦ (vHatL m)⁻¹) * (T.descendantMatrix - 1) *
        Matrix.diagonal (fun m ↦ r m * iHatU m) * iub1Mat T vHatL pL qL pGNom qGNom C) n i) +
      polySinVec N'' k'' * ((Matrix.diagonal (fun m ↦ (vHatL m)⁻¹) * (T.descendantMatrix - 1) *
        Matrix.diagonal (fun m ↦ x m * iHatU m) * iub1Mat T vHatL pL qL pGNom qGNom C) n i) := by
  simp [iub2Mat]

/-- Impedance-magnitude sensitivity matrix `Z` with `Z n i = √((R n i)² + (X n i)²)`. -/
noncomputable def impedanceMagMat {N : ℕ} (T : RadialTreeTopology N)
    (r x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n i ↦ Real.sqrt ((T.resistanceMatrix r n i) ^ 2 + (T.reactanceMatrix x n i) ^ 2)

/-- Entrywise evaluation of `impedanceMagMat`. -/
@[simp]
theorem impedanceMagMat_apply {N : ℕ} (T : RadialTreeTopology N) (r x : Fin N → ℝ)
    (n i : Fin N) :
    impedanceMagMat T r x n i =
      Real.sqrt ((T.resistanceMatrix r n i) ^ 2 + (T.reactanceMatrix x n i) ^ 2) := by rfl

/-- Nominal linearized DistFlow squared-voltage vector `ν̂^{nom}`. -/
def vNomVec {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom : Fin N → ℝ) : Fin N → ℝ :=
  (fun _ ↦ v₀) + (2 : ℝ) • (T.resistanceMatrix r *ᵥ (pGNom - pL)) +
    (2 : ℝ) • (T.reactanceMatrix x *ᵥ (qGNom - qL))

/-- Coordinate evaluation of `vNomVec`. -/
@[simp]
theorem vNomVec_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom : Fin N → ℝ) (n : Fin N) :
    vNomVec T v₀ r x pL qL pGNom qGNom n =
      v₀ + 2 * (T.resistanceMatrix r *ᵥ (pGNom - pL)) n +
        2 * (T.reactanceMatrix x *ᵥ (qGNom - qL)) n := by
  simp [vNomVec]

/-- Voltage upper-limit sensitivity matrix `W^{vub} := 2 Z D_C - (2 R D_{p̂^G} + 2 X D_{q̂^G})`. -/
noncomputable def vubMat {N : ℕ} (T : RadialTreeTopology N)
    (r x pGNom qGNom C : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • (impedanceMagMat T r x * Matrix.diagonal C) -
    ((2 : ℝ) • (T.resistanceMatrix r * Matrix.diagonal pGNom) +
      (2 : ℝ) • (T.reactanceMatrix x * Matrix.diagonal qGNom))

/-- Entrywise evaluation of `vubMat`. -/
@[simp]
theorem vubMat_apply {N : ℕ} (T : RadialTreeTopology N)
    (r x pGNom qGNom C : Fin N → ℝ) (n i : Fin N) :
    vubMat T r x pGNom qGNom C n i =
      2 * (impedanceMagMat T r x n i * C i) -
        (2 * (T.resistanceMatrix r n i * pGNom i) +
          2 * (T.reactanceMatrix x n i * qGNom i)) := by
  simp [vubMat]

/-- Lossless linearized DistFlow voltage lower-limit matrix
`W̃^{vlb} := 2 X D_C + 2 R D_{p̂^G} + 2 X D_{q̂^G}`. -/
def vlbTildeMat {N : ℕ} (T : RadialTreeTopology N)
    (r x pGNom qGNom C : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • (T.reactanceMatrix x * Matrix.diagonal C) +
    (2 : ℝ) • (T.resistanceMatrix r * Matrix.diagonal pGNom) +
    (2 : ℝ) • (T.reactanceMatrix x * Matrix.diagonal qGNom)

/-- Entrywise evaluation of `vlbTildeMat`. -/
@[simp]
theorem vlbTildeMat_apply {N : ℕ} (T : RadialTreeTopology N)
    (r x pGNom qGNom C : Fin N → ℝ) (n i : Fin N) :
    vlbTildeMat T r x pGNom qGNom C n i =
      2 * (T.reactanceMatrix x n i * C i) + 2 * (T.resistanceMatrix r n i * pGNom i) +
        2 * (T.reactanceMatrix x n i * qGNom i) := by
  simp [vlbTildeMat]

/-- Nonlinear DistFlow voltage lower-limit sensitivity matrix
`W^{vlb} := W̃^{vlb} - M D_{î^U} W^{iub1}`. -/
noncomputable def vlbMat {N : ℕ} (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  vlbTildeMat T r x pGNom qGNom C -
    T.lossVoltageMatrix r x * Matrix.diagonal iHatU * iub1Mat T vHatL pL qL pGNom qGNom C

/-- Unfolding of `vlbMat`. -/
theorem vlbMat_def {N : ℕ} (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ) :
    vlbMat T r x vHatL iHatU pL qL pGNom qGNom C =
      vlbTildeMat T r x pGNom qGNom C -
        T.lossVoltageMatrix r x * Matrix.diagonal iHatU *
          iub1Mat T vHatL pL qL pGNom qGNom C := by rfl

/-- Entrywise evaluation of `vlbMat`. -/
@[simp]
theorem vlbMat_apply {N : ℕ} (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ) (n i : Fin N) :
    vlbMat T r x vHatL iHatU pL qL pGNom qGNom C n i =
      vlbTildeMat T r x pGNom qGNom C n i -
        (T.lossVoltageMatrix r x * Matrix.diagonal iHatU *
          iub1Mat T vHatL pL qL pGNom qGNom C) n i := by
  simp [vlbMat]

/-- Canonical row-index equivalence identifying the three stacked constraint blocks of `(H, b)` in
`\eqref{eqn:Hb}` with `Fin (N'' * (N' * N) + (N + N))`. -/
def hbRowEquiv (N N' N'' : ℕ) :
    (Fin N'' × (Fin N' × Fin N)) ⊕ (Fin N ⊕ Fin N) ≃ Fin (N'' * (N' * N) + (N + N)) :=
  (((Equiv.prodCongr (Equiv.refl (Fin N'')) finProdFinEquiv).trans finProdFinEquiv).sumCongr
    finSumFinEquiv).trans finSumFinEquiv

/-- Stacked safety matrix `H := [W^{iub2}; W^{vub}; W^{vlb}]` of `\eqref{eqn:Hb}`. -/
noncomputable def hbMat {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ) :
    Matrix (Fin (N'' * (N' * N) + (N + N))) (Fin N) ℝ :=
  Matrix.of fun k i ↦
    match (hbRowEquiv N N' N'').symm k with
    | Sum.inl p => iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C p i
    | Sum.inr (Sum.inl n) => vubMat T r x pGNom qGNom C n i
    | Sum.inr (Sum.inr n) => vlbMat T r x vHatL iHatU pL qL pGNom qGNom C n i

/-- Stacked safety capacity vector `b` of `\eqref{eqn:Hb}`. -/
noncomputable def hbVec {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax : Fin N → ℝ) :
    Fin (N'' * (N' * N) + (N + N)) → ℝ :=
  fun k ↦
    match (hbRowEquiv N N' N'').symm k with
    | Sum.inl p =>
      kroneckerVec (fun _ : Fin N'' ↦ (1 : ℝ))
        (kroneckerVec (fun _ : Fin N' ↦ (1 : ℝ)) (fun n ↦ Real.sqrt (lMax n))) p -
        iub2Vec N' N'' T r x vHatL iHatU pL qL pGNom qGNom p
    | Sum.inr (Sum.inl n) => νMax n - vNomVec T v₀ r x pL qL pGNom qGNom n
    | Sum.inr (Sum.inr n) =>
      vNomVec T v₀ r x pL qL pGNom qGNom n +
        (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) n -
        νMin n

/-- Evaluation of `hbMat` on the `W^{iub2}` block. -/
@[simp]
theorem hbMat_iub2 {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ)
    (p : Fin N'' × (Fin N' × Fin N)) (i : Fin N) :
    hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C (hbRowEquiv N N' N'' (Sum.inl p)) i =
      iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C p i := by
  unfold hbMat; rw [Matrix.of_apply, Equiv.symm_apply_apply]

/-- Evaluation of `hbMat` on the `W^{vub}` block. -/
@[simp]
theorem hbMat_vub {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ) (n i : Fin N) :
    hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C
        (hbRowEquiv N N' N'' (Sum.inr (Sum.inl n))) i =
      vubMat T r x pGNom qGNom C n i := by
  unfold hbMat; rw [Matrix.of_apply, Equiv.symm_apply_apply]

/-- Evaluation of `hbMat` on the `W^{vlb}` block. -/
@[simp]
theorem hbMat_vlb {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ) (n i : Fin N) :
    hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C
        (hbRowEquiv N N' N'' (Sum.inr (Sum.inr n))) i =
      vlbMat T r x vHatL iHatU pL qL pGNom qGNom C n i := by
  unfold hbMat; rw [Matrix.of_apply, Equiv.symm_apply_apply]

/-- Evaluation of `hbVec` on the `I^{iub2}` block. -/
@[simp]
theorem hbVec_iub2 {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax : Fin N → ℝ)
    (p : Fin N'' × (Fin N' × Fin N)) :
    hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax
        (hbRowEquiv N N' N'' (Sum.inl p)) =
      Real.sqrt (lMax p.2.2) - iub2Vec N' N'' T r x vHatL iHatU pL qL pGNom qGNom p := by
  unfold hbVec; rw [Equiv.symm_apply_apply]; simp

/-- Evaluation of `hbVec` on the `νMax` block. -/
@[simp]
theorem hbVec_vub {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax : Fin N → ℝ) (n : Fin N) :
    hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax
        (hbRowEquiv N N' N'' (Sum.inr (Sum.inl n))) =
      νMax n - vNomVec T v₀ r x pL qL pGNom qGNom n := by
  unfold hbVec; rw [Equiv.symm_apply_apply]

/-- Evaluation of `hbVec` on the `νMin` block. -/
@[simp]
theorem hbVec_vlb {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax : Fin N → ℝ) (n : Fin N) :
    hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax
        (hbRowEquiv N N' N'' (Sum.inr (Sum.inr n))) =
      vNomVec T v₀ r x pL qL pGNom qGNom n +
        (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) n -
        νMin n := by
  unfold hbVec; rw [Equiv.symm_apply_apply]

/-- Exact equivalence splitting `hbMat *ᵥ u ≤ hbVec` into the three block constraints
`\eqref{eqn:iub_con}`, `\eqref{eqn:vub_con}`, and `\eqref{eqn:vlb_con}`. -/
theorem hbMat_mulVec_le_hbVec_iff {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x vHatL iHatU pL qL pGNom qGNom C νMin νMax lMax u : Fin N → ℝ) :
    hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u ≤
      hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax ↔
      (iub2Vec N' N'' T r x vHatL iHatU pL qL pGNom qGNom +
        iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u ≤
        kroneckerVec (fun _ : Fin N'' ↦ (1 : ℝ))
          (kroneckerVec (fun _ : Fin N' ↦ (1 : ℝ)) (fun n ↦ Real.sqrt (lMax n)))) ∧
      (vNomVec T v₀ r x pL qL pGNom qGNom + vubMat T r x pGNom qGNom C *ᵥ u ≤ νMax) ∧
      (νMin ≤ vNomVec T v₀ r x pL qL pGNom qGNom +
        (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) -
        vlbMat T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u) := by
  constructor
  · intro h
    refine ⟨fun p ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · have hp := h (hbRowEquiv N N' N'' (Sum.inl p))
      simp only [Matrix.mulVec, dotProduct, hbMat_iub2, hbVec_iub2, Pi.add_apply,
        kroneckerVec_apply, one_mul] at hp ⊢
      linarith
    · have hn := h (hbRowEquiv N N' N'' (Sum.inr (Sum.inl n)))
      simp only [Matrix.mulVec, dotProduct, hbMat_vub, hbVec_vub, Pi.add_apply] at hn ⊢
      linarith
    · have hn := h (hbRowEquiv N N' N'' (Sum.inr (Sum.inr n)))
      simp only [Matrix.mulVec, dotProduct, hbMat_vlb, hbVec_vlb, Pi.add_apply,
        Pi.sub_apply] at hn ⊢
      linarith
  · rintro ⟨h1, h2, h3⟩ k
    obtain ⟨s, rfl⟩ := (hbRowEquiv N N' N'').surjective k
    rcases s with p | (n | n)
    · have hp := h1 p
      simp only [Matrix.mulVec, dotProduct, hbMat_iub2, hbVec_iub2, Pi.add_apply,
        kroneckerVec_apply, one_mul] at hp ⊢
      linarith
    · have hn := h2 n
      simp only [Matrix.mulVec, dotProduct, hbMat_vub, hbVec_vub, Pi.add_apply] at hn ⊢
      linarith
    · have hn := h3 n
      simp only [Matrix.mulVec, dotProduct, hbMat_vlb, hbVec_vlb, Pi.add_apply,
        Pi.sub_apply] at hn ⊢
      linarith

/-- Linearized DistFlow stacked matrix `H̃ := [W^{vub}; W̃^{vlb}]` of
`\eqref{opt:bin_packing_LDF}`. -/
noncomputable def ldfHbMat {N : ℕ} (T : RadialTreeTopology N)
    (r x pGNom qGNom C : Fin N → ℝ) : Matrix (Fin (N + N)) (Fin N) ℝ :=
  Matrix.of fun k i ↦
    match finSumFinEquiv.symm k with
    | Sum.inl n => vubMat T r x pGNom qGNom C n i
    | Sum.inr n => vlbTildeMat T r x pGNom qGNom C n i

/-- Linearized DistFlow stacked capacity vector `b̃ := [νMax - ν̂^{nom}; ν̂^{nom} - νMin]` of
`\eqref{opt:bin_packing_LDF}`. -/
def ldfHbVec {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom νMin νMax : Fin N → ℝ) : Fin (N + N) → ℝ :=
  fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl n => νMax n - vNomVec T v₀ r x pL qL pGNom qGNom n
    | Sum.inr n => vNomVec T v₀ r x pL qL pGNom qGNom n - νMin n

/-- Evaluation of `ldfHbMat` on the upper-voltage block. -/
@[simp]
theorem ldfHbMat_vub {N : ℕ} (T : RadialTreeTopology N)
    (r x pGNom qGNom C : Fin N → ℝ) (n i : Fin N) :
    ldfHbMat T r x pGNom qGNom C (Fin.castAdd N n) i =
      vubMat T r x pGNom qGNom C n i := by
  rw [← finSumFinEquiv_apply_left]
  unfold ldfHbMat; rw [Matrix.of_apply, Equiv.symm_apply_apply]

/-- Evaluation of `ldfHbMat` on the lower-voltage block. -/
@[simp]
theorem ldfHbMat_vlb {N : ℕ} (T : RadialTreeTopology N)
    (r x pGNom qGNom C : Fin N → ℝ) (n i : Fin N) :
    ldfHbMat T r x pGNom qGNom C (n.addNat N) i =
      vlbTildeMat T r x pGNom qGNom C n i := by
  rw [← Fin.natAdd_eq_addNat, ← finSumFinEquiv_apply_right]
  unfold ldfHbMat; rw [Matrix.of_apply, Equiv.symm_apply_apply]

/-- Evaluation of `ldfHbVec` on the upper-voltage block. -/
@[simp]
theorem ldfHbVec_vub {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom νMin νMax : Fin N → ℝ) (n : Fin N) :
    ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax (Fin.castAdd N n) =
      νMax n - vNomVec T v₀ r x pL qL pGNom qGNom n := by
  rw [← finSumFinEquiv_apply_left]
  unfold ldfHbVec; rw [Equiv.symm_apply_apply]

/-- Evaluation of `ldfHbVec` on the lower-voltage block. -/
@[simp]
theorem ldfHbVec_vlb {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom νMin νMax : Fin N → ℝ) (n : Fin N) :
    ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax (n.addNat N) =
      vNomVec T v₀ r x pL qL pGNom qGNom n - νMin n := by
  rw [← Fin.natAdd_eq_addNat, ← finSumFinEquiv_apply_right]
  unfold ldfHbVec; rw [Equiv.symm_apply_apply]

/-- Exact equivalence splitting `ldfHbMat *ᵥ u ≤ ldfHbVec` into the linearized DistFlow upper and
lower voltage constraints. -/
theorem ldfHbMat_mulVec_le_ldfHbVec_iff {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νMin νMax u : Fin N → ℝ) :
    ldfHbMat T r x pGNom qGNom C *ᵥ u ≤ ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax ↔
      (vNomVec T v₀ r x pL qL pGNom qGNom + vubMat T r x pGNom qGNom C *ᵥ u ≤ νMax) ∧
      (νMin ≤ vNomVec T v₀ r x pL qL pGNom qGNom - vlbTildeMat T r x pGNom qGNom C *ᵥ u) := by
  constructor
  · intro h
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · have hn := h (Fin.castAdd N n)
      simp only [Matrix.mulVec, dotProduct, ldfHbMat_vub, ldfHbVec_vub, Pi.add_apply] at hn ⊢
      linarith
    · have hn := h (n.addNat N)
      simp only [Matrix.mulVec, dotProduct, ldfHbMat_vlb, ldfHbVec_vlb, Pi.sub_apply] at hn ⊢
      linarith
  · rintro ⟨h1, h2⟩ k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    rcases s with n | n
    · have hn := h1 n
      simp only [finSumFinEquiv_apply_left, Matrix.mulVec, dotProduct, ldfHbMat_vub,
        ldfHbVec_vub, Pi.add_apply] at hn ⊢
      linarith
    · have hn := h2 n
      simp only [finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat, Matrix.mulVec, dotProduct,
        ldfHbMat_vlb, ldfHbVec_vlb, Pi.sub_apply] at hn ⊢
      linarith

end Papers.arxiv_2307_12277
