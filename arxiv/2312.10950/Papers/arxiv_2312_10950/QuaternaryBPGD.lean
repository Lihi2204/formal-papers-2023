module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Yao, Waleed Abu Laban, Christian
   Häger, Alexandre Graell i Amat, Henry D. Pfister, "Belief Propagation Decoding of Quantum
   LDPC Codes with Guided Decimation", arXiv:2312.10950 (v2), https://arxiv.org/abs/2312.10950v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10950.StabilizerCodes
public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Tactic.FinCases

/-!
# Quaternary Belief Propagation with Guided Decimation (Q-BPGD)

This module formalizes Section 6 (`\label{sec:QBPGD}`, Equations (37)–(43), and Algorithm 3
`\label{alg:Q-BPGD}`) of Yao, Abu Laban, Häger, Graell i Amat, and Pfister, *Belief Propagation
Decoding of Quantum LDPC Codes with Guided Decimation* (`arXiv:2312.10950v2`), under standard
Lean axioms on canonical `PaperLib` carriers (`Matrix.pauliI`/`X`/`Z`/`Y`,
`Matrix.pauliHermSingle`, `Matrix.pauliHermOp`, `Matrix.pauliOp`, `QuantumCode.symplecticPairing`,
`QuantumCode.IsCSSPair`, and `CodingTheory.TannerGraph`).

## Main declarations

* **Quaternary Pauli Representation & Depolarizing Channel**: `quatToSymplectic`,
  `symplecticToQuat`, `quatVecToSymplectic`, `symplecticVecToQuat`, `quatPauliSingle`,
  `quatPauliOp`, `quatPauliOp_example_five`, `quatPauliOp_comm_pauliHermOp_row`,
  `depolarizingSinglePMF`, `sum_depolarizingSinglePMF`, `depolarizingPMF`, `sum_depolarizingPMF`.
* **Quaternary Beliefs, Reliability, & Soft-to-Hard Decimation Limit**: `IsQuatProbDist`,
  `quatNormalize`, `quatReliability`, `quatHardDecision`, `quatHardDecision_maximal`,
  `quatHardDecisionVec`, `quatSoftDecimate`, `isQuatProbDist_quatSoftDecimate`,
  `tendsto_quatSoftDecimate_zero`, `quatDecimatedMsg`, `quatNormalize_quatDecimatedMsg`,
  `tendsto_quatDecimatedMsg_zero`.
* **Quaternary Sum-Product BP & Algorithm 3 (Q-BPGD)**: `stabilizerTannerGraph`,
  `localSymplectic`, `sum_localSymplectic_eq_pauliSyndrome`, `qbpCommDiff`, `qbpC2V`, `qbpV2C`,
  `qbpPosterior`, `qbpInitV2C`, `QBPResult`, `qbpRunFrom`, `qbpRunFrom_some_syndrome`,
  `QBPGDResult`, `qbpgdLoop`, `qbpgdRun`, `qbpgdRun_some_syndrome`, `qbpgdRun_roundsUsed_le`,
  `qbpgdRun_decimatedCount_le`, `qbpgdRun_bpItersUsed_le`, `qbpgdRun_mono_rounds`,
  `qbpgdRun_zero_syndrome_converges`, and `qbpgdRun_fourQubitCSS_converges`.

## Source correspondence

* Section 6 (lines 1623–1645, Eq. (37)): `quatToSymplectic`, `symplecticToQuat`,
  `quatPauliSingle`, `quatPauliOp`, `quatPauliOp_example_five`, `depolarizingSinglePMF`,
  `depolarizingPMF`, `stabilizerTannerGraph`.
* Section 6 (lines 1675–1721, Eqs. (38)–(43)): `IsQuatProbDist`, `quatReliability`,
  `quatHardDecision`, `quatSoftDecimate`, `quatDecimatedMsg`, `tendsto_quatSoftDecimate_zero`.
* Algorithm 3 (`\label{alg:Q-BPGD}`, lines 1646–1673): `qbpC2V`, `qbpV2C`, `qbpPosterior`,
  `QBPResult`, `qbpRunFrom`, `QBPGDResult`, `qbpgdLoop`, `qbpgdRun`.

## Formalization notes

None in Section 6. Note that Eq. (42) and Algorithm 3 write the decimated channel message as
$(1 - \epsilon, \epsilon, \epsilon, \epsilon)$ (sum $1 + 2\epsilon$), which normalizes to
`quatSoftDecimate (3 * ε / (1 + 2 * ε)) qStar` (`quatNormalize_quatDecimatedMsg`).
-/

public section
noncomputable section

open CodingTheory Filter Finset Function Matrix PaperLib PaperLib.QuantumCode QuantumCode
open scoped BigOperators Topology

namespace Papers.arxiv_2312_10950

/-! ### 1. Quaternary Pauli Representation and Depolarizing Channel -/

section QuaternaryPauli
variable {n : ℕ}

/-- Maps a quaternary Pauli symbol (`0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`) to its symplectic pair. -/
def quatToSymplectic : Fin 4 → ZMod 2 × ZMod 2
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1)
theorem quatToSymplectic_def (q : Fin 4) :
    quatToSymplectic q = match q with | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1) := by
  rfl
@[simp] theorem quatToSymplectic_zero : quatToSymplectic 0 = (0, 0) := by rfl
@[simp] theorem quatToSymplectic_one : quatToSymplectic 1 = (1, 0) := by rfl
@[simp] theorem quatToSymplectic_two : quatToSymplectic 2 = (1, 1) := by rfl
@[simp] theorem quatToSymplectic_three : quatToSymplectic 3 = (0, 1) := by rfl

/-- Maps a binary symplectic pair `(x, z)` back to its quaternary Pauli symbol in `Fin 4`. -/
def symplecticToQuat (p : ZMod 2 × ZMod 2) : Fin 4 :=
  if p.1 = 0 then (if p.2 = 0 then 0 else 3) else (if p.2 = 0 then 1 else 2)
theorem symplecticToQuat_def (p : ZMod 2 × ZMod 2) :
    symplecticToQuat p =
      if p.1 = 0 then (if p.2 = 0 then 0 else 3) else (if p.2 = 0 then 1 else 2) := by rfl
@[simp] theorem symplecticToQuat_zero_zero : symplecticToQuat (0, 0) = 0 := by rfl
@[simp] theorem symplecticToQuat_one_zero : symplecticToQuat (1, 0) = 1 := by rfl
@[simp] theorem symplecticToQuat_one_one : symplecticToQuat (1, 1) = 2 := by rfl
@[simp] theorem symplecticToQuat_zero_one : symplecticToQuat (0, 1) = 3 := by rfl

@[simp] theorem quatToSymplectic_symplecticToQuat (p : ZMod 2 × ZMod 2) :
    quatToSymplectic (symplecticToQuat p) = p := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
@[simp] theorem symplecticToQuat_quatToSymplectic (q : Fin 4) :
    symplecticToQuat (quatToSymplectic q) = q := by fin_cases q <;> rfl

/-- Maps a quaternary error vector $e \in \{0, 1, 2, 3\}^n$ to its binary symplectic pair. -/
def quatVecToSymplectic (e : Fin n → Fin 4) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun i ↦ (quatToSymplectic (e i)).1, fun i ↦ (quatToSymplectic (e i)).2)
theorem quatVecToSymplectic_def (e : Fin n → Fin 4) :
    quatVecToSymplectic e =
      (fun i ↦ (quatToSymplectic (e i)).1, fun i ↦ (quatToSymplectic (e i)).2) := by rfl
@[simp, grind =] theorem quatVecToSymplectic_fst (e : Fin n → Fin 4) (i : Fin n) :
    (quatVecToSymplectic e).1 i = (quatToSymplectic (e i)).1 := by rfl
@[simp, grind =] theorem quatVecToSymplectic_snd (e : Fin n → Fin 4) (i : Fin n) :
    (quatVecToSymplectic e).2 i = (quatToSymplectic (e i)).2 := by rfl
@[simp] theorem quatVecToSymplectic_zero : quatVecToSymplectic (0 : Fin n → Fin 4) = 0 := by
  ext i <;> rfl

/-- Maps a binary symplectic pair $(x, z)$ to its quaternary error vector in $\{0, 1, 2, 3\}^n$. -/
def symplecticVecToQuat (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin n → Fin 4 :=
  fun i ↦ symplecticToQuat (e.1 i, e.2 i)
theorem symplecticVecToQuat_def (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    symplecticVecToQuat e = fun i ↦ symplecticToQuat (e.1 i, e.2 i) := by rfl
@[simp, grind =] theorem symplecticVecToQuat_apply (e : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (i : Fin n) : symplecticVecToQuat e i = symplecticToQuat (e.1 i, e.2 i) := by rfl
@[simp] theorem quatVecToSymplectic_symplecticVecToQuat (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    quatVecToSymplectic (symplecticVecToQuat e) = e := by
  ext i <;> simp [quatToSymplectic_symplecticToQuat]
@[simp] theorem symplecticVecToQuat_quatVecToSymplectic (e : Fin n → Fin 4) :
    symplecticVecToQuat (quatVecToSymplectic e) = e := by
  ext i; simp [symplecticToQuat_quatToSymplectic]

@[simp] theorem pauliSymplecticWeight_quatVecToSymplectic (e : Fin n → Fin 4) :
    pauliSymplecticWeight (quatVecToSymplectic e).1 (quatVecToSymplectic e).2 = hammingNorm e := by
  rw [pauliSymplecticWeight_def, hammingNorm]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, quatVecToSymplectic_fst,
    quatVecToSymplectic_snd]
  generalize e i = q; fin_cases q <;> decide

/-- Single-qubit Hermitian Pauli matrix for `q : Fin 4` via canonical `Matrix.pauliHermSingle`. -/
def quatPauliSingle (q : Fin 4) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.pauliHermSingle (quatToSymplectic q).1 (quatToSymplectic q).2
theorem quatPauliSingle_def (q : Fin 4) :
    quatPauliSingle q =
      Matrix.pauliHermSingle (quatToSymplectic q).1 (quatToSymplectic q).2 := by rfl
@[simp] theorem quatPauliSingle_zero : quatPauliSingle 0 = Matrix.pauliI :=
  Matrix.pauliHermSingle_zero_zero
@[simp] theorem quatPauliSingle_one : quatPauliSingle 1 = Matrix.pauliX :=
  Matrix.pauliHermSingle_one_zero
@[simp] theorem quatPauliSingle_two : quatPauliSingle 2 = Matrix.pauliY :=
  Matrix.pauliHermSingle_one_one
@[simp] theorem quatPauliSingle_three : quatPauliSingle 3 = Matrix.pauliZ :=
  Matrix.pauliHermSingle_zero_one

/-- $n$-qubit Hermitian Pauli operator $E(e)$ via canonical `Matrix.pauliHermOp`. -/
def quatPauliOp (e : Fin n → Fin 4) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.pauliHermOp (quatVecToSymplectic e).1 (quatVecToSymplectic e).2
theorem quatPauliOp_def (e : Fin n → Fin 4) :
    quatPauliOp e = Matrix.pauliHermOp (quatVecToSymplectic e).1 (quatVecToSymplectic e).2 := by
  rfl
theorem quatPauliOp_eq_piKronecker (e : Fin n → Fin 4) :
    quatPauliOp e = Matrix.piKronecker fun i ↦ quatPauliSingle (e i) := by
  rw [quatPauliOp_def, Matrix.pauliHermOp_def]; rfl
theorem quatPauliOp_eq_smul_pauliOp (e : Fin n → Fin 4) :
    quatPauliOp e =
      (Complex.I ^ (∑ i : Fin n,
        ((quatVecToSymplectic e).1 i * (quatVecToSymplectic e).2 i).val)) •
        Matrix.pauliOp (quatVecToSymplectic e).1 (quatVecToSymplectic e).2 :=
  Matrix.pauliHermOp_eq_smul_pauliOp _ _
@[simp] theorem quatPauliOp_zero : quatPauliOp (0 : Fin n → Fin 4) = 1 := by
  rw [quatPauliOp_eq_smul_pauliOp]; simp [Matrix.pauliOp_zero_zero]

/-- Explicit 5-qubit quaternary Pauli example:
$E(q = (1, 0, 2, 3, 0)) = X \otimes I \otimes Y \otimes Z \otimes I$. -/
theorem quatPauliOp_example_five :
    quatPauliOp (![1, 0, 2, 3, 0] : Fin 5 → Fin 4) =
      Matrix.piKronecker ![Matrix.pauliX, Matrix.pauliI, Matrix.pauliY, Matrix.pauliZ,
        Matrix.pauliI] := by
  rw [quatPauliOp_eq_piKronecker]; congr 1; ext i; fin_cases i <;> simp

/-- Commutation between stabilizer check `(Hx.row c, Hz.row c)` and `quatPauliOp e` is governed
by `pauliSyndrome Hx Hz (quatVecToSymplectic e) c` via `QuantumCode.symplecticPairing`. -/
theorem quatPauliOp_comm_pauliHermOp_row {ρ : Type*} (Hx Hz : Matrix ρ (Fin n) (ZMod 2))
    (c : ρ) (e : Fin n → Fin 4) :
    Matrix.pauliHermOp (Hx.row c) (Hz.row c) * quatPauliOp e =
      (-1 : ℂ) ^ (pauliSyndrome Hx Hz (quatVecToSymplectic e) c).val •
        (quatPauliOp e * Matrix.pauliHermOp (Hx.row c) (Hz.row c)) := by
  rw [quatPauliOp_eq_smul_pauliOp, Matrix.pauliHermOp_eq_smul_pauliOp,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.pauliOp_mul_comm, pauliSyndrome_apply]
  simp only [smul_smul]; congr 1; ring

/-- Single-qubit depolarizing channel PMF assigning $1 - p$ to $I$ and $p / 3$ to $X, Y, Z$. -/
def depolarizingSinglePMF (p : ℝ) (q : Fin 4) : ℝ := if q = 0 then 1 - p else p / 3
theorem depolarizingSinglePMF_def (p : ℝ) (q : Fin 4) :
    depolarizingSinglePMF p q = if q = 0 then 1 - p else p / 3 := by rfl
@[simp] theorem depolarizingSinglePMF_zero (p : ℝ) : depolarizingSinglePMF p 0 = 1 - p := by rfl
@[simp] theorem depolarizingSinglePMF_one (p : ℝ) : depolarizingSinglePMF p 1 = p / 3 := by rfl
@[simp] theorem depolarizingSinglePMF_two (p : ℝ) : depolarizingSinglePMF p 2 = p / 3 := by rfl
@[simp] theorem depolarizingSinglePMF_three (p : ℝ) : depolarizingSinglePMF p 3 = p / 3 := by rfl
theorem depolarizingSinglePMF_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (q : Fin 4) :
    0 ≤ depolarizingSinglePMF p q := by fin_cases q <;> simp <;> linarith
theorem depolarizingSinglePMF_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (q : Fin 4) :
    0 < depolarizingSinglePMF p q := by fin_cases q <;> simp <;> linarith
@[simp] theorem sum_depolarizingSinglePMF (p : ℝ) : ∑ q : Fin 4, depolarizingSinglePMF p q = 1 := by
  simp [Fin.sum_univ_four]; ring

/-- Independent $n$-qubit depolarizing channel PMF on quaternary error vectors. -/
def depolarizingPMF (p : ℝ) (e : Fin n → Fin 4) : ℝ :=
  ∏ i : Fin n, depolarizingSinglePMF p (e i)
theorem depolarizingPMF_def (p : ℝ) (e : Fin n → Fin 4) :
    depolarizingPMF p e = ∏ i : Fin n, depolarizingSinglePMF p (e i) := by rfl
theorem depolarizingPMF_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : Fin n → Fin 4) :
    0 ≤ depolarizingPMF p e := Finset.prod_nonneg fun i _ ↦ depolarizingSinglePMF_nonneg h0 h1 (e i)
theorem depolarizingPMF_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (e : Fin n → Fin 4) :
    0 < depolarizingPMF p e := Finset.prod_pos fun i _ ↦ depolarizingSinglePMF_pos h0 h1 (e i)
@[simp] theorem sum_depolarizingPMF (p : ℝ) : ∑ e : Fin n → Fin 4, depolarizingPMF p e = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin n) (q : Fin 4) ↦ depolarizingSinglePMF p q)).symm
  simpa [depolarizingPMF_def, sum_depolarizingSinglePMF] using h

end QuaternaryPauli

/-! ### 2. Quaternary BP Messages, Reliability, and Soft-to-Hard Decimation Limit -/

section QuaternaryBeliefs
variable {n : ℕ}

/-- Predicate stating that `v : Fin 4 → ℝ` is a quaternary probability distribution. -/
def IsQuatProbDist (v : Fin 4 → ℝ) : Prop := (∀ q : Fin 4, 0 ≤ v q) ∧ ∑ q : Fin 4, v q = 1
theorem isQuatProbDist_def (v : Fin 4 → ℝ) :
    IsQuatProbDist v = ((∀ q : Fin 4, 0 ≤ v q) ∧ ∑ q : Fin 4, v q = 1) := by rfl
@[simp, grind =] theorem isQuatProbDist_iff {v : Fin 4 → ℝ} :
    IsQuatProbDist v ↔ (∀ q : Fin 4, 0 ≤ v q) ∧ ∑ q : Fin 4, v q = 1 := by rfl
theorem isQuatProbDist_depolarizingSinglePMF {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsQuatProbDist (depolarizingSinglePMF p) :=
  ⟨depolarizingSinglePMF_nonneg h0 h1, sum_depolarizingSinglePMF p⟩

/-- Normalizes a nonnegative quaternary message vector, defaulting to uniform if total is `0`. -/
def quatNormalize (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if ∑ q : Fin 4, v q = 0 then fun _ ↦ (1 : ℝ) / 4 else fun q ↦ v q / ∑ a : Fin 4, v a
theorem quatNormalize_def (v : Fin 4 → ℝ) :
    quatNormalize v =
      if ∑ q : Fin 4, v q = 0 then fun _ ↦ (1 : ℝ) / 4 else fun q ↦ v q / ∑ a : Fin 4, v a := by
  rfl
theorem isQuatProbDist_quatNormalize {v : Fin 4 → ℝ} (hv : ∀ q : Fin 4, 0 ≤ v q) :
    IsQuatProbDist (quatNormalize v) := by
  rw [quatNormalize_def]; split_ifs with hZ
  · exact ⟨fun _ ↦ by norm_num, by simp⟩
  · have hZpos : 0 < ∑ a : Fin 4, v a :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ ↦ hv a) (Ne.symm hZ)
    exact ⟨fun q ↦ div_nonneg (hv q) hZpos.le, by rw [← Finset.sum_div, div_self hZ]⟩
theorem quatNormalize_eq_self {v : Fin 4 → ℝ} (hv : IsQuatProbDist v) :
    quatNormalize v = v := by ext q; rw [quatNormalize_def, hv.2]; simp

/-- Variable-node reliability $\gamma(v_i) = \max_{q \in \mathrm{Fin}\,4} p_{v_i, q}$. -/
def quatReliability (v : Fin 4 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty v
theorem quatReliability_def (v : Fin 4 → ℝ) :
    quatReliability v = Finset.univ.sup' Finset.univ_nonempty v := by rfl
theorem le_quatReliability (v : Fin 4 → ℝ) (q : Fin 4) : v q ≤ quatReliability v :=
  Finset.le_sup' v (Finset.mem_univ q)
theorem one_fourth_le_quatReliability {v : Fin 4 → ℝ} (hv : IsQuatProbDist v) :
    1 / 4 ≤ quatReliability v := by
  have hsum : (1 : ℝ) ≤ ∑ _q : Fin 4, quatReliability v := by
    rw [← hv.2]; exact Finset.sum_le_sum fun q _ ↦ le_quatReliability v q
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum; linarith
theorem quatReliability_le_one {v : Fin 4 → ℝ} (hv : IsQuatProbDist v) :
    quatReliability v ≤ 1 := by
  rw [quatReliability_def, Finset.sup'_le_iff]; intro q _; rw [← hv.2]
  exact Finset.single_le_sum (fun a _ ↦ hv.1 a) (Finset.mem_univ q)

/-- Deterministic hard-decision maximizer $\arg\max_{q \in \mathrm{Fin}\,4} v(q)$. -/
def quatHardDecision (v : Fin 4 → ℝ) : Fin 4 :=
  let b01 : Fin 4 := if v 1 ≤ v 0 then 0 else 1
  let b23 : Fin 4 := if v 3 ≤ v 2 then 2 else 3
  if v b23 ≤ v b01 then b01 else b23
theorem quatHardDecision_def (v : Fin 4 → ℝ) :
    quatHardDecision v =
      let b01 : Fin 4 := if v 1 ≤ v 0 then 0 else 1
      let b23 : Fin 4 := if v 3 ≤ v 2 then 2 else 3
      if v b23 ≤ v b01 then b01 else b23 := by rfl
theorem quatHardDecision_maximal (v : Fin 4 → ℝ) (q : Fin 4) :
    v q ≤ v (quatHardDecision v) := by
  rw [quatHardDecision_def]; dsimp only
  match q with | 0 | 1 | 2 | 3 => split_ifs <;> linarith
theorem apply_quatHardDecision_eq_quatReliability (v : Fin 4 → ℝ) :
    v (quatHardDecision v) = quatReliability v :=
  le_antisymm (le_quatReliability v _)
    (by rw [quatReliability_def, Finset.sup'_le_iff]; intro q _; exact quatHardDecision_maximal v q)
theorem quatHardDecision_eq_zero_of_lt {v : Fin 4 → ℝ} (h : ∀ q : Fin 4, q ≠ 0 → v q < v 0) :
    quatHardDecision v = 0 := by
  have h1 : v 1 ≤ v 0 := (h 1 (by decide)).le; have h2 : v 2 ≤ v 0 := (h 2 (by decide)).le
  have h3 : v 3 ≤ v 0 := (h 3 (by decide)).le
  rw [quatHardDecision_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim]; split_ifs <;> rfl

/-- Coordinatewise hard decision $\widehat{q}_i = \arg\max_q p_{v_i, q}$ on `Fin n`. -/
def quatHardDecisionVec (pv : Fin n → Fin 4 → ℝ) : Fin n → Fin 4 := fun i ↦ quatHardDecision (pv i)
theorem quatHardDecisionVec_def (pv : Fin n → Fin 4 → ℝ) :
    quatHardDecisionVec pv = fun i ↦ quatHardDecision (pv i) := by rfl
@[simp, grind =] theorem quatHardDecisionVec_apply (pv : Fin n → Fin 4 → ℝ) (i : Fin n) :
    quatHardDecisionVec pv i = quatHardDecision (pv i) := by rfl

/-- Normalized soft-decimation distribution placing $1 - \epsilon$ on `qStar` and $\epsilon / 3$
on the other three symbols. -/
def quatSoftDecimate (ε : ℝ) (qStar : Fin 4) : Fin 4 → ℝ :=
  fun q ↦ if q = qStar then 1 - ε else ε / 3
theorem quatSoftDecimate_def (ε : ℝ) (qStar : Fin 4) :
    quatSoftDecimate ε qStar = fun q ↦ if q = qStar then 1 - ε else ε / 3 := by rfl
@[simp, grind =] theorem quatSoftDecimate_apply (ε : ℝ) (qStar q : Fin 4) :
    quatSoftDecimate ε qStar q = if q = qStar then 1 - ε else ε / 3 := by rfl
theorem isQuatProbDist_quatSoftDecimate {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (qStar : Fin 4) :
    IsQuatProbDist (quatSoftDecimate ε qStar) := by
  refine ⟨fun q ↦ by rw [quatSoftDecimate_apply]; split_ifs <;> linarith, ?_⟩
  fin_cases qStar <;> simp [Fin.sum_univ_four] <;> ring

/-- As $\epsilon \to 0$, `quatSoftDecimate ε qStar` converges to `Pi.single qStar 1`. -/
theorem tendsto_quatSoftDecimate_zero (qStar : Fin 4) :
    Tendsto (fun ε : ℝ ↦ quatSoftDecimate ε qStar) (nhds 0) (nhds (Pi.single qStar 1)) := by
  rw [tendsto_pi_nhds]; intro q; by_cases hq : q = qStar
  · subst hq; simp only [quatSoftDecimate_apply, ↓reduceIte, Pi.single_eq_same]
    have hcont : Continuous (fun ε : ℝ ↦ 1 - ε) := continuous_const.sub continuous_id
    simpa using hcont.tendsto 0
  · simp only [quatSoftDecimate_apply, hq, ↓reduceIte, Pi.single_eq_of_ne hq]
    have hcont : Continuous (fun ε : ℝ ↦ ε / 3) := continuous_id.div_const 3
    simpa using hcont.tendsto 0

/-- Unnormalized Q-BPGD decimated channel message assigning $1 - \epsilon$ to `qStar` and
$\epsilon$ to the other three symbols. -/
def quatDecimatedMsg (ε : ℝ) (qStar : Fin 4) : Fin 4 → ℝ := fun q ↦ if q = qStar then 1 - ε else ε
theorem quatDecimatedMsg_def (ε : ℝ) (qStar : Fin 4) :
    quatDecimatedMsg ε qStar = fun q ↦ if q = qStar then 1 - ε else ε := by rfl
@[simp, grind =] theorem quatDecimatedMsg_apply (ε : ℝ) (qStar q : Fin 4) :
    quatDecimatedMsg ε qStar q = if q = qStar then 1 - ε else ε := by rfl
theorem quatDecimatedMsg_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (qStar q : Fin 4) :
    0 ≤ quatDecimatedMsg ε qStar q := by rw [quatDecimatedMsg_apply]; split_ifs <;> linarith
theorem sum_quatDecimatedMsg (ε : ℝ) (qStar : Fin 4) :
    ∑ q : Fin 4, quatDecimatedMsg ε qStar q = 1 + 2 * ε := by
  fin_cases qStar <;> simp [Fin.sum_univ_four] <;> ring
theorem quatNormalize_quatDecimatedMsg {ε : ℝ} (h : 1 + 2 * ε ≠ 0) (qStar : Fin 4) :
    quatNormalize (quatDecimatedMsg ε qStar) = quatSoftDecimate (3 * ε / (1 + 2 * ε)) qStar := by
  ext q
  rw [quatNormalize_def, sum_quatDecimatedMsg, ite_eq_right_iff.mpr fun hn ↦ (h hn).elim]
  simp only [quatDecimatedMsg_apply, quatSoftDecimate_apply]
  split_ifs
  · rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff h]; ring
  · field_simp [h]
theorem tendsto_quatDecimatedMsg_zero (qStar : Fin 4) :
    Tendsto (fun ε : ℝ ↦ quatDecimatedMsg ε qStar) (nhds 0) (nhds (Pi.single qStar 1)) := by
  rw [tendsto_pi_nhds]; intro q; by_cases hq : q = qStar
  · subst hq; simp only [quatDecimatedMsg_apply, ↓reduceIte, Pi.single_eq_same]
    have hcont : Continuous (fun ε : ℝ ↦ 1 - ε) := continuous_const.sub continuous_id
    simpa using hcont.tendsto 0
  · simp only [quatDecimatedMsg_apply, hq, ↓reduceIte, Pi.single_eq_of_ne hq]; exact tendsto_id

end QuaternaryBeliefs

/-! ### 3. Quaternary Sum-Product BP and Algorithm 3 (Q-BPGD) -/

section QuaternaryBPAndGD
variable {ρ : Type*} {n : ℕ}

/-- Tanner graph of a stabilizer parity-check pair `(Hx, Hz)`. -/
def stabilizerTannerGraph [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) :
    TannerGraph (Fin n) ρ where
  adj i c := Hx c i ≠ 0 ∨ Hz c i ≠ 0
theorem stabilizerTannerGraph_def [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) :
    (stabilizerTannerGraph Hx Hz).adj = fun i c ↦ Hx c i ≠ 0 ∨ Hz c i ≠ 0 := by rfl
@[simp, grind =] theorem stabilizerTannerGraph_adj [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2))
    (i : Fin n) (c : ρ) : (stabilizerTannerGraph Hx Hz).adj i c ↔ Hx c i ≠ 0 ∨ Hz c i ≠ 0 := by rfl

/-- Single-qubit symplectic commutation bit between stabilizer entry `(hx, hz)` and `q : Fin 4`. -/
def localSymplectic (hx hz : ZMod 2) (q : Fin 4) : ZMod 2 :=
  hx * (quatToSymplectic q).2 + hz * (quatToSymplectic q).1
theorem localSymplectic_def (hx hz : ZMod 2) (q : Fin 4) :
    localSymplectic hx hz q = hx * (quatToSymplectic q).2 + hz * (quatToSymplectic q).1 := by rfl
@[simp] theorem localSymplectic_zero (hx hz : ZMod 2) : localSymplectic hx hz 0 = 0 := by
  simp [localSymplectic_def]

theorem sum_localSymplectic_eq_pauliSyndrome [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2))
    (c : ρ) (e : Fin n → Fin 4) :
    ∑ i ∈ (stabilizerTannerGraph Hx Hz).vnNeighbors c, localSymplectic (Hx c i) (Hz c i) (e i) =
      pauliSyndrome Hx Hz (quatVecToSymplectic e) c := by
  have hsum :
      ∑ i ∈ (stabilizerTannerGraph Hx Hz).vnNeighbors c, localSymplectic (Hx c i) (Hz c i) (e i) =
        ∑ i : Fin n, localSymplectic (Hx c i) (Hz c i) (e i) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [TannerGraph.mem_vnNeighbors, stabilizerTannerGraph_adj, not_or, not_not] at hi
    simp [localSymplectic_def, hi.1, hi.2]
  rw [hsum, pauliSyndrome_apply, symplecticPairing_def]
  simp [localSymplectic_def, dotProduct, Matrix.row, Finset.sum_add_distrib]

/-- Commutation–anticommutation difference $\delta_{j \to c}$ of a V2C message `v2c j c`. -/
def qbpCommDiff (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (v2c : Fin n → ρ → Fin 4 → ℝ)
    (c : ρ) (j : Fin n) : ℝ :=
  ∑ a : Fin 4, (-1 : ℝ) ^ (localSymplectic (Hx c j) (Hz c j) a).val * v2c j c a
theorem qbpCommDiff_def (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (v2c : Fin n → ρ → Fin 4 → ℝ)
    (c : ρ) (j : Fin n) :
    qbpCommDiff Hx Hz v2c c j =
      ∑ a : Fin 4, (-1 : ℝ) ^ (localSymplectic (Hx c j) (Hz c j) a).val * v2c j c a := by rfl

private lemma abs_qbpCommDiff_le (Hx Hz : Matrix ρ (Fin n) (ZMod 2))
    {v2c : Fin n → ρ → Fin 4 → ℝ} (hv : ∀ j c a, 0 ≤ v2c j c a) (c : ρ) (j : Fin n) :
    |qbpCommDiff Hx Hz v2c c j| ≤ ∑ a : Fin 4, v2c j c a := by
  rw [qbpCommDiff_def]
  calc |∑ a : Fin 4, (-1 : ℝ) ^ (localSymplectic (Hx c j) (Hz c j) a).val * v2c j c a|
      ≤ ∑ a : Fin 4, |(-1 : ℝ) ^ (localSymplectic (Hx c j) (Hz c j) a).val * v2c j c a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin 4, v2c j c a := Finset.sum_congr rfl fun a _ ↦ by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hv j c a)]

/-- Quaternary sum-product check-to-variable (C2V) message update. -/
def qbpC2V [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (s : ρ → ZMod 2)
    (v2c : Fin n → ρ → Fin 4 → ℝ) (c : ρ) (i : Fin n) (q : Fin 4) : ℝ :=
  let nbrs := ((stabilizerTannerGraph Hx Hz).vnNeighbors c).erase i
  ((∏ j ∈ nbrs, ∑ a : Fin 4, v2c j c a) +
    (-1 : ℝ) ^ (s c + localSymplectic (Hx c i) (Hz c i) q).val *
      (∏ j ∈ nbrs, qbpCommDiff Hx Hz v2c c j)) / 2
theorem qbpC2V_def [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (s : ρ → ZMod 2)
    (v2c : Fin n → ρ → Fin 4 → ℝ) (c : ρ) (i : Fin n) (q : Fin 4) :
    qbpC2V Hx Hz s v2c c i q =
      let nbrs := ((stabilizerTannerGraph Hx Hz).vnNeighbors c).erase i
      ((∏ j ∈ nbrs, ∑ a : Fin 4, v2c j c a) +
        (-1 : ℝ) ^ (s c + localSymplectic (Hx c i) (Hz c i) q).val *
          (∏ j ∈ nbrs, qbpCommDiff Hx Hz v2c c j)) / 2 := by rfl
theorem qbpC2V_nonneg [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (s : ρ → ZMod 2)
    {v2c : Fin n → ρ → Fin 4 → ℝ} (hv : ∀ j c a, 0 ≤ v2c j c a) (c : ρ) (i : Fin n) (q : Fin 4) :
    0 ≤ qbpC2V Hx Hz s v2c c i q := by
  rw [qbpC2V_def]; dsimp only
  set nbrs := ((stabilizerTannerGraph Hx Hz).vnNeighbors c).erase i
  have hle : |∏ j ∈ nbrs, qbpCommDiff Hx Hz v2c c j| ≤ ∏ j ∈ nbrs, ∑ a : Fin 4, v2c j c a := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ abs_qbpCommDiff_le Hx Hz hv c j
  have hsign : |(-1 : ℝ) ^ (s c + localSymplectic (Hx c i) (Hz c i) q).val *
      ∏ j ∈ nbrs, qbpCommDiff Hx Hz v2c c j| ≤ ∏ j ∈ nbrs, ∑ a : Fin 4, v2c j c a := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hle
  linarith [(abs_le.mp hsign).1]

/-- Normalized quaternary variable-to-check (V2C) message update. -/
def qbpV2C [Fintype ρ] [DecidableEq ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (s : ρ → ZMod 2)
    (μ : Fin n → Fin 4 → ℝ) (v2c : Fin n → ρ → Fin 4 → ℝ) (i : Fin n) (c : ρ) : Fin 4 → ℝ :=
  quatNormalize fun q ↦
    μ i q * ∏ c' ∈ ((stabilizerTannerGraph Hx Hz).checkNeighbors i).erase c,
      qbpC2V Hx Hz s v2c c' i q
theorem qbpV2C_def [Fintype ρ] [DecidableEq ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2))
    (s : ρ → ZMod 2) (μ : Fin n → Fin 4 → ℝ) (v2c : Fin n → ρ → Fin 4 → ℝ) (i : Fin n) (c : ρ) :
    qbpV2C Hx Hz s μ v2c i c = quatNormalize fun q ↦
      μ i q * ∏ c' ∈ ((stabilizerTannerGraph Hx Hz).checkNeighbors i).erase c,
        qbpC2V Hx Hz s v2c c' i q := by rfl
theorem isQuatProbDist_qbpV2C [Fintype ρ] [DecidableEq ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2))
    (s : ρ → ZMod 2) {μ : Fin n → Fin 4 → ℝ} (hμ : ∀ i q, 0 ≤ μ i q)
    {v2c : Fin n → ρ → Fin 4 → ℝ} (hv : ∀ j c a, 0 ≤ v2c j c a) (i : Fin n) (c : ρ) :
    IsQuatProbDist (qbpV2C Hx Hz s μ v2c i c) :=
  isQuatProbDist_quatNormalize fun q ↦
    mul_nonneg (hμ i q) (Finset.prod_nonneg fun c' _ ↦ qbpC2V_nonneg Hx Hz s hv c' i q)

/-- Normalized quaternary posterior marginal belief at variable node `i`. -/
def qbpPosterior [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (s : ρ → ZMod 2)
    (μ : Fin n → Fin 4 → ℝ) (v2c : Fin n → ρ → Fin 4 → ℝ) (i : Fin n) : Fin 4 → ℝ :=
  quatNormalize fun q ↦
    μ i q * ∏ c ∈ (stabilizerTannerGraph Hx Hz).checkNeighbors i, qbpC2V Hx Hz s v2c c i q
theorem qbpPosterior_def [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (s : ρ → ZMod 2)
    (μ : Fin n → Fin 4 → ℝ) (v2c : Fin n → ρ → Fin 4 → ℝ) (i : Fin n) :
    qbpPosterior Hx Hz s μ v2c i = quatNormalize fun q ↦
      μ i q * ∏ c ∈ (stabilizerTannerGraph Hx Hz).checkNeighbors i,
        qbpC2V Hx Hz s v2c c i q := by rfl
theorem isQuatProbDist_qbpPosterior [Fintype ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2))
    (s : ρ → ZMod 2) {μ : Fin n → Fin 4 → ℝ} (hμ : ∀ i q, 0 ≤ μ i q)
    {v2c : Fin n → ρ → Fin 4 → ℝ} (hv : ∀ j c a, 0 ≤ v2c j c a) (i : Fin n) :
    IsQuatProbDist (qbpPosterior Hx Hz s μ v2c i) :=
  isQuatProbDist_quatNormalize fun q ↦
    mul_nonneg (hμ i q) (Finset.prod_nonneg fun c _ ↦ qbpC2V_nonneg Hx Hz s hv c i q)

/-- Initial quaternary V2C message table seeded from channel priors `μ`. -/
def qbpInitV2C (μ : Fin n → Fin 4 → ℝ) : Fin n → ρ → Fin 4 → ℝ := fun i _ ↦ quatNormalize (μ i)
theorem qbpInitV2C_def (μ : Fin n → Fin 4 → ℝ) :
    qbpInitV2C (ρ := ρ) μ = fun i _ ↦ quatNormalize (μ i) := by rfl
@[simp, grind =] theorem qbpInitV2C_apply (μ : Fin n → Fin 4 → ℝ) (i : Fin n) (c : ρ) :
    qbpInitV2C μ i c = quatNormalize (μ i) := by rfl
theorem isQuatProbDist_qbpInitV2C {μ : Fin n → Fin 4 → ℝ} (hμ : ∀ i q, 0 ≤ μ i q)
    (i : Fin n) (c : ρ) : IsQuatProbDist (qbpInitV2C μ i c) :=
  isQuatProbDist_quatNormalize (hμ i)

/-- Output of running quaternary BP (`qbpRunFrom`), threading V2C messages for Q-BPGD. -/
structure QBPResult (ρ : Type*) (n : ℕ) where
  /-- Syndrome-matching quaternary error estimate, or `none`. -/ estimate : Option (Fin n → Fin 4)
  /-- Final normalized posterior beliefs per variable node. -/ posterior : Fin n → Fin 4 → ℝ
  /-- Final variable-to-check messages threaded across rounds. -/ v2c : Fin n → ρ → Fin 4 → ℝ
  /-- Number of Q-BP iterations executed. -/ itersUsed : ℕ

/-- Selects a maximizer of `f : α → ℝ` on a nonempty finite set `S`. -/
def argmaxOn {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) : α :=
  Classical.choose (Finset.exists_max_image S f hS)
theorem argmaxOn_mem {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    argmaxOn S hS f ∈ S := (Classical.choose_spec (Finset.exists_max_image S f hS)).1
theorem le_apply_argmaxOn {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    {x : α} (hx : x ∈ S) : f x ≤ f (argmaxOn S hS f) :=
  (Classical.choose_spec (Finset.exists_max_image S f hS)).2 x hx

/-- Output of the multi-round Q-BPGD decoder (Algorithm 3). -/
structure QBPGDResult (n : ℕ) where
  /-- Syndrome-matching quaternary error estimate, or `none`. -/ estimate : Option (Fin n → Fin 4)
  /-- Number of decimation rounds executed. -/ roundsUsed : ℕ
  /-- Number of variable nodes decimated. -/ decimatedCount : ℕ
  /-- Total Q-BP iterations executed across all rounds. -/ bpItersUsed : ℕ

section IterativeDecoders
variable [Fintype ρ] [DecidableEq ρ] (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) (s : ρ → ZMod 2)

/-- Runs up to `T` iterations of quaternary BP from `v2c`, stopping early on syndrome match.
For `T ≥ 1`, the returned `posterior` is the final executed iteration's Q-BP posterior belief
(avoiding any extra uncounted check-to-variable pass). -/
def qbpRunFrom (μ : Fin n → Fin 4 → ℝ) : ℕ → (Fin n → ρ → Fin 4 → ℝ) → QBPResult ρ n
  | 0, v2c => ⟨none, μ, v2c, 0⟩
  | 1, v2c =>
    let pv := qbpPosterior Hx Hz s μ v2c
    let v2c' := qbpV2C Hx Hz s μ v2c
    let eHat := quatHardDecisionVec pv
    if pauliSyndrome Hx Hz (quatVecToSymplectic eHat) = s then ⟨some eHat, pv, v2c', 1⟩
    else ⟨none, pv, v2c', 1⟩
  | t + 2, v2c =>
    let pv := qbpPosterior Hx Hz s μ v2c
    let v2c' := qbpV2C Hx Hz s μ v2c
    let eHat := quatHardDecisionVec pv
    if pauliSyndrome Hx Hz (quatVecToSymplectic eHat) = s then ⟨some eHat, pv, v2c', 1⟩
    else
      let res := qbpRunFrom μ (t + 1) v2c'
      ⟨res.estimate, res.posterior, res.v2c, res.itersUsed + 1⟩

/-- After a single Q-BP iteration (`T = 1`), `qbpRunFrom` returns `qbpPosterior Hx Hz s μ v2c`. -/
theorem qbpRunFrom_one_posterior (μ : Fin n → Fin 4 → ℝ) (v2c : Fin n → ρ → Fin 4 → ℝ) :
    (qbpRunFrom Hx Hz s μ 1 v2c).posterior = qbpPosterior Hx Hz s μ v2c := by
  simp only [qbpRunFrom]; split_ifs <;> rfl

theorem qbpRunFrom_some_syndrome (μ : Fin n → Fin 4 → ℝ) (T : ℕ) (v2c : Fin n → ρ → Fin 4 → ℝ)
    {eHat : Fin n → Fin 4} (h : (qbpRunFrom Hx Hz s μ T v2c).estimate = some eHat) :
    pauliSyndrome Hx Hz (quatVecToSymplectic eHat) = s := by
  induction T generalizing v2c with
  | zero => simp [qbpRunFrom] at h
  | succ t ih =>
    cases t with
    | zero =>
      simp only [qbpRunFrom] at h; split_ifs at h with hsyn
      injection h with heq; subst heq; exact hsyn
    | succ t' =>
      simp only [qbpRunFrom] at h; split_ifs at h with hsyn
      · injection h with heq; subst heq; exact hsyn
      · exact ih _ h

theorem qbpRunFrom_itersUsed_le (μ : Fin n → Fin 4 → ℝ) (T : ℕ) (v2c : Fin n → ρ → Fin 4 → ℝ) :
    (qbpRunFrom Hx Hz s μ T v2c).itersUsed ≤ T := by
  induction T generalizing v2c with
  | zero => simp [qbpRunFrom]
  | succ t ih =>
    cases t with
    | zero => simp only [qbpRunFrom]; split_ifs <;> exact le_rfl
    | succ t' =>
      simp only [qbpRunFrom]; split_ifs
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (ih _)

/-- Multi-round Q-BPGD recursion threading channel priors `μ`, undecimated set `Vu`, and
quaternary V2C messages `v2c` across rounds. -/
def qbpgdLoop (ε : ℝ) (T : ℕ) :
    ℕ → Finset (Fin n) → (Fin n → Fin 4 → ℝ) → (Fin n → ρ → Fin 4 → ℝ) → QBPGDResult n
  | 0, _, _, _ => ⟨none, 0, 0, 0⟩
  | r + 1, Vu, μ, v2c =>
    let bp := qbpRunFrom Hx Hz s μ T v2c
    match bp.estimate with
    | some eHat => ⟨some eHat, 1, 0, bp.itersUsed⟩
    | none =>
      let eHat := quatHardDecisionVec bp.posterior
      if pauliSyndrome Hx Hz (quatVecToSymplectic eHat) = s then ⟨some eHat, 1, 0, bp.itersUsed⟩
      else if hVu : Vu.Nonempty then
        let vi := argmaxOn Vu hVu (fun i ↦ quatReliability (bp.posterior i))
        let qStar := quatHardDecision (bp.posterior vi)
        let μ' := Function.update μ vi (quatDecimatedMsg ε qStar)
        let res := qbpgdLoop ε T r (Vu.erase vi) μ' bp.v2c
        ⟨res.estimate, res.roundsUsed + 1, res.decimatedCount + 1, bp.itersUsed + res.bpItersUsed⟩
      else ⟨none, 1, 0, bp.itersUsed⟩

/-- Full Q-BPGD decoder (Algorithm 3) over depolarizing noise `(p, ε, T, R)`. -/
def qbpgdRun (p ε : ℝ) (T R : ℕ) : QBPGDResult n :=
  let μ0 : Fin n → Fin 4 → ℝ := fun _ ↦ depolarizingSinglePMF p
  qbpgdLoop Hx Hz s ε T R Finset.univ μ0 (qbpInitV2C μ0)
theorem qbpgdRun_def (p ε : ℝ) (T R : ℕ) :
    qbpgdRun Hx Hz s p ε T R =
      let μ0 : Fin n → Fin 4 → ℝ := fun _ ↦ depolarizingSinglePMF p
      qbpgdLoop Hx Hz s ε T R Finset.univ μ0 (qbpInitV2C μ0) := by rfl

theorem qbpgdLoop_some_syndrome (ε : ℝ) (T R : ℕ) (Vu : Finset (Fin n)) (μ : Fin n → Fin 4 → ℝ)
    (v2c : Fin n → ρ → Fin 4 → ℝ) {eHat : Fin n → Fin 4}
    (h : (qbpgdLoop Hx Hz s ε T R Vu μ v2c).estimate = some eHat) :
    pauliSyndrome Hx Hz (quatVecToSymplectic eHat) = s := by
  induction R generalizing Vu μ v2c with
  | zero => simp [qbpgdLoop] at h
  | succ r ih =>
    simp only [qbpgdLoop] at h
    cases hbp : (qbpRunFrom Hx Hz s μ T v2c).estimate with
    | some e' =>
      rw [hbp] at h; simp only at h; injection h with heq; subst heq
      exact qbpRunFrom_some_syndrome Hx Hz s μ T v2c hbp
    | none =>
      rw [hbp] at h; simp only at h; split_ifs at h with hsyn hVu
      · injection h with heq; subst heq; exact hsyn
      · exact ih _ _ _ h
theorem qbpgdRun_some_syndrome (p ε : ℝ) (T R : ℕ) {eHat : Fin n → Fin 4}
    (h : (qbpgdRun Hx Hz s p ε T R).estimate = some eHat) :
    pauliSyndrome Hx Hz (quatVecToSymplectic eHat) = s :=
  qbpgdLoop_some_syndrome Hx Hz s ε T R Finset.univ _ _ h

private lemma qbpgdLoop_bounds (ε : ℝ) (T R : ℕ) (Vu : Finset (Fin n)) (μ : Fin n → Fin 4 → ℝ)
    (v2c : Fin n → ρ → Fin 4 → ℝ) :
    (qbpgdLoop Hx Hz s ε T R Vu μ v2c).roundsUsed ≤ R ∧
      (qbpgdLoop Hx Hz s ε T R Vu μ v2c).decimatedCount ≤ min R Vu.card ∧
      (qbpgdLoop Hx Hz s ε T R Vu μ v2c).bpItersUsed ≤ R * T := by
  induction R generalizing Vu μ v2c with
  | zero => simp [qbpgdLoop]
  | succ r ih =>
    simp only [qbpgdLoop]
    have hbp := qbpRunFrom_itersUsed_le Hx Hz s μ T v2c
    have hle1 : (qbpRunFrom Hx Hz s μ T v2c).itersUsed ≤ (r + 1) * T :=
      le_trans hbp (by simpa using Nat.mul_le_mul_right T (Nat.succ_le_succ (Nat.zero_le r)))
    cases (qbpRunFrom Hx Hz s μ T v2c).estimate with
    | some _ => exact ⟨by simp, by simp, hle1⟩
    | none =>
      simp only; split_ifs with hsyn hVu
      · exact ⟨by simp, by simp, hle1⟩
      · set vi := argmaxOn Vu hVu
          (fun i ↦ quatReliability ((qbpRunFrom Hx Hz s μ T v2c).posterior i))
        have hcard : (Vu.erase vi).card = Vu.card - 1 := Finset.card_erase_of_mem (argmaxOn_mem ..)
        have hpos : 1 ≤ Vu.card := Finset.one_le_card.mpr hVu
        obtain ⟨hr, hd, hi⟩ := ih (Vu.erase vi) (Function.update μ vi
          (quatDecimatedMsg ε (quatHardDecision ((qbpRunFrom Hx Hz s μ T v2c).posterior vi))))
          (qbpRunFrom Hx Hz s μ T v2c).v2c
        rw [hcard] at hd
        refine ⟨Nat.succ_le_succ hr, by dsimp only; omega, ?_⟩
        calc (qbpRunFrom Hx Hz s μ T v2c).itersUsed + _ ≤ T + r * T := Nat.add_le_add hbp hi
          _ = (r + 1) * T := by ring
      · exact ⟨by simp, by simp, hle1⟩

theorem qbpgdLoop_roundsUsed_le (ε : ℝ) (T R : ℕ) (Vu : Finset (Fin n)) (μ : Fin n → Fin 4 → ℝ)
    (v2c : Fin n → ρ → Fin 4 → ℝ) : (qbpgdLoop Hx Hz s ε T R Vu μ v2c).roundsUsed ≤ R :=
  (qbpgdLoop_bounds Hx Hz s ε T R Vu μ v2c).1
theorem qbpgdRun_roundsUsed_le (p ε : ℝ) (T R : ℕ) : (qbpgdRun Hx Hz s p ε T R).roundsUsed ≤ R :=
  qbpgdLoop_roundsUsed_le Hx Hz s ε T R Finset.univ _ _
theorem qbpgdLoop_decimatedCount_le (ε : ℝ) (T R : ℕ) (Vu : Finset (Fin n))
    (μ : Fin n → Fin 4 → ℝ) (v2c : Fin n → ρ → Fin 4 → ℝ) :
    (qbpgdLoop Hx Hz s ε T R Vu μ v2c).decimatedCount ≤ min R Vu.card :=
  (qbpgdLoop_bounds Hx Hz s ε T R Vu μ v2c).2.1
theorem qbpgdRun_decimatedCount_le (p ε : ℝ) (T R : ℕ) :
    (qbpgdRun Hx Hz s p ε T R).decimatedCount ≤ min R n := by
  simpa [qbpgdRun_def] using qbpgdLoop_decimatedCount_le Hx Hz s ε T R Finset.univ _ _
theorem qbpgdLoop_bpItersUsed_le (ε : ℝ) (T R : ℕ) (Vu : Finset (Fin n)) (μ : Fin n → Fin 4 → ℝ)
    (v2c : Fin n → ρ → Fin 4 → ℝ) : (qbpgdLoop Hx Hz s ε T R Vu μ v2c).bpItersUsed ≤ R * T :=
  (qbpgdLoop_bounds Hx Hz s ε T R Vu μ v2c).2.2
theorem qbpgdRun_bpItersUsed_le (p ε : ℝ) (T R : ℕ) :
    (qbpgdRun Hx Hz s p ε T R).bpItersUsed ≤ R * T :=
  qbpgdLoop_bpItersUsed_le Hx Hz s ε T R Finset.univ _ _

theorem qbpgdLoop_mono_rounds (ε : ℝ) (T : ℕ) {R₁ R₂ : ℕ} (hle : R₁ ≤ R₂) (Vu : Finset (Fin n))
    (μ : Fin n → Fin 4 → ℝ) (v2c : Fin n → ρ → Fin 4 → ℝ) {eHat : Fin n → Fin 4}
    (h : (qbpgdLoop Hx Hz s ε T R₁ Vu μ v2c).estimate = some eHat) :
    qbpgdLoop Hx Hz s ε T R₂ Vu μ v2c = qbpgdLoop Hx Hz s ε T R₁ Vu μ v2c := by
  induction R₁ generalizing R₂ Vu μ v2c with
  | zero => simp [qbpgdLoop] at h
  | succ r₁ ih =>
    obtain ⟨r₂, rfl⟩ : ∃ r₂, R₂ = r₂ + 1 := ⟨R₂ - 1, by omega⟩
    simp only [qbpgdLoop] at h ⊢
    cases hbp : (qbpRunFrom Hx Hz s μ T v2c).estimate with
    | some _ => rfl
    | none =>
      rw [hbp] at h; simp only at h ⊢; split_ifs at h ⊢ with hsyn hVu
      · rfl
      · rw [ih (by omega) _ _ _ h]
theorem qbpgdRun_mono_rounds (p ε : ℝ) (T : ℕ) {R₁ R₂ : ℕ} (hle : R₁ ≤ R₂) {eHat : Fin n → Fin 4}
    (h : (qbpgdRun Hx Hz s p ε T R₁).estimate = some eHat) :
    qbpgdRun Hx Hz s p ε T R₂ = qbpgdRun Hx Hz s p ε T R₁ :=
  qbpgdLoop_mono_rounds Hx Hz s ε T hle Finset.univ _ _ h

end IterativeDecoders

private lemma qbpCommDiff_depolarizing_nonneg (Hx Hz : Matrix ρ (Fin n) (ZMod 2))
    {p : ℝ} (hp : p ≤ 3 / 4) (c : ρ) (j : Fin n) :
    0 ≤ qbpCommDiff Hx Hz (fun _ _ ↦ depolarizingSinglePMF p) c j := by
  rw [qbpCommDiff_def, Fin.sum_univ_four]
  have hv0 : (0 : ZMod 2).val = 0 := rfl; have hv1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl; have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  generalize Hx c j = hx; generalize Hz c j = hz
  rcases hc hx with rfl | rfl <;> rcases hc hz with rfl | rfl <;>
    simp [localSymplectic, h11, hv0, hv1] <;> linarith

/-- On any stabilizer code with zero syndrome and $0 \le p < 3/4$, Q-BPGD recovers `some 0`
whenever `T ≥ 1` and `R ≥ 1`. -/
theorem qbpgdRun_zero_syndrome_converges [Fintype ρ] [DecidableEq ρ]
    (Hx Hz : Matrix ρ (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 ≤ p) (hp : p < 3 / 4) (ε : ℝ)
    {T R : ℕ} (hT : 1 ≤ T) (hR : 1 ≤ R) : (qbpgdRun Hx Hz 0 p ε T R).estimate = some 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  have h1 : p ≤ 1 := by linarith
  have hinit : qbpInitV2C (ρ := ρ) (fun _ : Fin n ↦ depolarizingSinglePMF p) =
      fun _ _ ↦ depolarizingSinglePMF p := by
    ext i c q
    rw [qbpInitV2C_apply, quatNormalize_eq_self (isQuatProbDist_depolarizingSinglePMF h0 h1)]
  have hhd : quatHardDecisionVec
      (qbpPosterior Hx Hz 0 (fun _ ↦ depolarizingSinglePMF p)
        (fun _ _ ↦ depolarizingSinglePMF p)) = 0 := by
    funext i; rw [quatHardDecisionVec_apply]; apply quatHardDecision_eq_zero_of_lt; intro q hq
    rw [qbpPosterior_def, quatNormalize_def]
    set f : Fin 4 → ℝ := fun a ↦ depolarizingSinglePMF p a *
      ∏ c ∈ (stabilizerTannerGraph Hx Hz).checkNeighbors i,
        qbpC2V Hx Hz 0 (fun _ _ ↦ depolarizingSinglePMF p) c i a
    have hpd : ∀ c, 0 ≤ ∏ j ∈ ((stabilizerTannerGraph Hx Hz).vnNeighbors c).erase i,
        qbpCommDiff Hx Hz (fun _ _ ↦ depolarizingSinglePMF p) c j := fun c ↦
      Finset.prod_nonneg fun j _ ↦ qbpCommDiff_depolarizing_nonneg Hx Hz hp.le c j
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hc2v_le : ∀ c a, qbpC2V Hx Hz 0 (fun _ _ ↦ depolarizingSinglePMF p) c i a ≤
        qbpC2V Hx Hz 0 (fun _ _ ↦ depolarizingSinglePMF p) c i 0 := fun c a ↦ by
      rw [qbpC2V_def, qbpC2V_def]; dsimp only
      simp only [Pi.zero_apply, zero_add, localSymplectic_zero, hv0, pow_zero, one_mul]
      have hsign : (-1 : ℝ) ^ (localSymplectic (Hx c i) (Hz c i) a).val ≤ 1 := by
        rcases Nat.even_or_odd (localSymplectic (Hx c i) (Hz c i) a).val with he | ho
        · rw [he.neg_one_pow]
        · rw [ho.neg_one_pow]; norm_num
      linarith [mul_le_mul_of_nonneg_right hsign (hpd c)]
    have hc2v0_pos : ∀ c, 0 < qbpC2V Hx Hz 0 (fun _ _ ↦ depolarizingSinglePMF p) c i 0 := fun c ↦ by
      rw [qbpC2V_def]; dsimp only
      simp only [Pi.zero_apply, zero_add, localSymplectic_zero, hv0, pow_zero, one_mul,
        sum_depolarizingSinglePMF, Finset.prod_const_one]; linarith [hpd c]
    set nbrsC := (stabilizerTannerGraph Hx Hz).checkNeighbors i
    have hprod_pos : 0 < ∏ c ∈ nbrsC, qbpC2V Hx Hz 0 (fun _ _ ↦ depolarizingSinglePMF p) c i 0 :=
      Finset.prod_pos fun c _ ↦ hc2v0_pos c
    have hprod_le := Finset.prod_le_prod₀ (s := nbrsC)
      (fun c _ ↦ qbpC2V_nonneg Hx Hz 0 (fun _ _ a ↦ depolarizingSinglePMF_nonneg h0 h1 a) c i q)
      (fun c _ ↦ hc2v_le c q)
    have hZpos : 0 < ∑ a : Fin 4, f a := lt_of_lt_of_le (mul_pos (by simp; linarith) hprod_pos)
      (Finset.single_le_sum (fun a _ ↦ mul_nonneg (depolarizingSinglePMF_nonneg h0 h1 a)
        (Finset.prod_nonneg fun c _ ↦
          qbpC2V_nonneg Hx Hz 0 (fun _ _ b ↦ depolarizingSinglePMF_nonneg h0 h1 b) c i a))
        (Finset.mem_univ 0))
    rw [ite_eq_right_iff.mpr fun hn ↦ (hZpos.ne' hn).elim]
    have hμ_lt : depolarizingSinglePMF p q < depolarizingSinglePMF p 0 := by
      rw [depolarizingSinglePMF_def, ite_eq_right_iff.mpr fun h ↦ (hq h).elim,
        depolarizingSinglePMF_zero]; linarith
    exact div_lt_div_of_pos_right (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hprod_le (depolarizingSinglePMF_nonneg h0 h1 q))
      (mul_lt_mul_of_pos_right hμ_lt hprod_pos)) hZpos
  rw [qbpgdRun_def]; dsimp only; rw [hinit, qbpgdLoop]
  cases t <;>
    simp only [qbpRunFrom, hhd, quatVecToSymplectic_zero, pauliSyndrome_zero, ↓reduceIte]

/-- Parity-check matrix $[1, 1, 1, 1]$ of the $[[4, 2, 2]]$ CSS error-detecting code. -/
def fourQubitCSSCheck : Matrix (Fin 1) (Fin 4) (ZMod 2) := !![1, 1, 1, 1]
theorem fourQubitCSSCheck_def : fourQubitCSSCheck = !![(1 : ZMod 2), 1, 1, 1] := by rfl
theorem fourQubitCSSCheck_isCSSPair : IsCSSPair fourQubitCSSCheck fourQubitCSSCheck := by
  rw [isCSSPair_iff]; ext i j; fin_cases i; fin_cases j; decide

/-- Concrete non-vacuity witness: Q-BPGD succeeds on the genuine $[[4, 2, 2]]$ CSS code over
depolarizing noise with $p = 1/10$ and $\epsilon = 10^{-10}$. -/
theorem qbpgdRun_fourQubitCSS_converges :
    let Hx := cssHx fourQubitCSSCheck fourQubitCSSCheck
    let Hz := cssHz fourQubitCSSCheck fourQubitCSSCheck
    (qbpgdRun Hx Hz 0 (1 / 10) (1 / 10 ^ 10) 1 4).estimate = some 0 ∧
      pauliSyndrome Hx Hz (quatVecToSymplectic (0 : Fin 4 → Fin 4)) = 0 := by
  dsimp only
  exact ⟨qbpgdRun_zero_syndrome_converges _ _ (by norm_num) (by norm_num) _ (by omega) (by omega),
    by simp⟩

end QuaternaryBPAndGD

end Papers.arxiv_2312_10950
end
end
