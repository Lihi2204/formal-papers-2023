module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guannan Chen, Mohammadali Foroozandeh,
   Chris Budd, Pranav Singh, "Quantum simulation of highly-oscillatory many-body Hamiltonians
   for near-term devices", arXiv:2312.08310 (v1), https://arxiv.org/abs/2312.08310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.YoshidaSplitting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2312_08310.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Exact Component Exponentials, Elementary Gate Decompositions, and Circuit Complexity

Exact single-axis exponential factorizations, elementary quantum gate decompositions for Ising
coupling gates, the distance-grouped parallel two-qubit edge schedule, and exact gate-count and
circuit-depth formulas for Trotter, Strang, Yoshida, and Modified Yoshida time-stepping circuits
in `arXiv:2312.08310v1`.

## Main declarations

- **Rotation and Ising gates, exact component exponentials**: `rotGate`, `isingGate`,
  `rotGate_mem_unitaryGroup`, `isingGate_mem_unitaryGroup`, `rotGate_commute_rotGate`,
  `rotGate_commute_isingGate`, `isingGate_commute_isingGate`,
  `exp_smul_axisComponent_eq_prod`, `exp_smul_axisComponent_eq_prod_symm`.
- **Elementary gate decompositions**: `cnotPerm`, `cnotGate`, `phaseGate`,
  `cnotGate_mem_unitaryGroup`, `phaseGate_mem_unitaryGroup`, `cnotGate_conj_pauliSite_X`,
  `cnotGate_conj_pauliSite_Z`, `phaseGate_pi_div_two_conj_pauliSite_X`,
  `isingGate_XX_eq_cnot_rx_cnot`, `isingGate_ZZ_eq_cnot_rz_cnot`,
  `isingGate_YY_eq_repaired_circuit`, `fig2PrintedRyyCircuit`, `fig2PrintedRyyCircuit_zero`,
  `fig2PrintedRyyCircuit_zero_ne_isingGate_zero`.
- **Distance-grouped parallel schedule**: `SymPair`, `card_symPair`,
  `distanceScheduleCouplingDepth`, `distanceScheduleCouplingDepth_even`,
  `distanceScheduleCouplingDepth_odd`, `distanceScheduleLayer`, `distanceScheduleLayer_disjoint`,
  `distanceScheduleLayer_surjective`, `distanceScheduleLayerOp`,
  `exp_smul_axisComponent_eq_distanceSchedule_prod`.
- **Gate-count and circuit-depth formulas (Tables 1 and 2)**: `componentGate1`, `componentGate2`,
  `componentDepth`, `trotterGate1`, `trotterGate2`, `strangGate1`, `strangGate2`, `yoshidaGate1`,
  `yoshidaGate2`, `modYoshidaGate1`, `modYoshidaGate2`, `trotterDepth`, `strangDepth`,
  `yoshidaDepth`, `modYoshidaDepth`, together with exact algebraic identities covering Tables 1
  and 2 (both printed and repaired $R_{yy}$ single-qubit gate counts).

## Source correspondence

- `3_approx_matrix_exp.tex` (`arXiv:2312.08310v1`):
  `\label{eq: single component of splitting general}`, `\label{eq: single component of splitting}`.
- `4_trotterized_circuit.tex` (`arXiv:2312.08310v1`):
  `\label{fig: rotation gate}`, `\label{tbl: circuit depth}`.

## Formalization Notes

- In `4_trotterized_circuit.tex` (`arXiv:2312.08310v1`), the printed $R_{yy}(\theta)$ circuit
  applies $P(\pi / 2)$ only on
  qubit $k$ on both sides, which evaluates to $Z_k \neq I = R_{yy}(0)$ at $\theta = 0$
  (`fig2PrintedRyyCircuit_zero_ne_isingGate_zero`). Applying $P(\pi / 2)$ on both qubits $j, k$ on
  the left and $P(-\pi / 2)$ on both qubits $j, k$ on the right restores $R_{yy}(\theta)$ exactly
  (`isingGate_YY_eq_repaired_circuit`). Because the paired phase gates act in parallel on qubits
  $j$ and $k$, the $R_{yy}$ layer depth stays $5$ (leaving Table 2 unchanged), while the
  single-qubit gate count per $R_{yy}$ gate increases from $3$ to $5$ in Table 1(a)(ii) and
  Table 1(b)(ii).
-/

@[expose] public section

namespace Papers.arxiv_2312_08310

open scoped Matrix MatrixGroups Matrix.Norms.L2Operator

/-- File-local real normed algebra structure on $M$-qubit matrices under the $\ell^2$
operator norm. -/
noncomputable local instance instCircuitMatrixL2OpNormedAlgebraReal {M : ℕ} :
    NormedAlgebra ℝ (QubitMat M) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### 1. Rotation and Ising Gates and Exact Single-Component Exponentials -/

/-- Single-qubit Pauli-$\alpha$ rotation gate $R_\alpha(\theta) = e^{-i(\theta/2)\alpha_k}$
acting on qubit $k$, implementing $e^{-ic\alpha_k}$ with $\theta = 2c$. -/
noncomputable def rotGate {M : ℕ} (α : PauliAxis) (k : Fin M) (θ : ℝ) : QubitMat M :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliSite M α k)

/-- Definitional formula for `rotGate`. -/
lemma rotGate_def {M : ℕ} (α : PauliAxis) (k : Fin M) (θ : ℝ) :
    rotGate α k θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliSite M α k) := rfl

@[simp] lemma rotGate_zero {M : ℕ} (α : PauliAxis) (k : Fin M) : rotGate α k 0 = 1 := by
  simp [rotGate_def]

/-- Composition law for single-qubit rotations along the same axis and qubit. -/
lemma rotGate_add {M : ℕ} (α : PauliAxis) (k : Fin M) (θ₁ θ₂ : ℝ) :
    rotGate α k (θ₁ + θ₂) = rotGate α k θ₁ * rotGate α k θ₂ := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  rw [rotGate_def, rotGate_def, rotGate_def, ← NormedSpace.exp_add_of_commute]
  · congr 1; rw [← add_smul]; congr 1; push_cast; ring
  · exact ((Commute.refl (pauliSite M α k)).smul_left _).smul_right _

/-- Every single-qubit Pauli rotation gate is unitary. -/
theorem rotGate_mem_unitaryGroup {M : ℕ} (α : PauliAxis) (k : Fin M) (θ : ℝ) :
    rotGate α k θ ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ := by
  rw [rotGate_def]
  refine NumericalAnalysis.exp_mem_unitary_of_skew ?_
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, pauliSite_conjTranspose]
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
    ← neg_smul, neg_mul]

/-- Two-qubit Ising coupling gate $R_{\alpha\alpha}(\theta) = e^{-i(\theta/2)\alpha_j\alpha_k}$
acting on qubits $j$ and $k$, implementing $e^{-ic\alpha_j\alpha_k}$ with $\theta = 2c$. -/
noncomputable def isingGate {M : ℕ} (α : PauliAxis) (j k : Fin M) (θ : ℝ) : QubitMat M :=
  NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • (pauliSite M α j * pauliSite M α k))

/-- Definitional formula for `isingGate`. -/
lemma isingGate_def {M : ℕ} (α : PauliAxis) (j k : Fin M) (θ : ℝ) :
    isingGate α j k θ =
      NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • (pauliSite M α j * pauliSite M α k)) :=
  rfl

@[simp] lemma isingGate_zero {M : ℕ} (α : PauliAxis) (j k : Fin M) : isingGate α j k 0 = 1 := by
  simp [isingGate_def]

/-- Sitewise Pauli operators along the same axis commute on all pairs of sites. -/
lemma pauliSite_commute_same {M : ℕ} (α : PauliAxis) (j k : Fin M) :
    Commute (pauliSite M α j) (pauliSite M α k) := by
  rw [← siteOp_pauliMat, ← siteOp_pauliMat]
  exact sub_eq_zero.mp (comm_siteOp_same (pauliMat α) j k)

private lemma pauliSite_commute_mul {M : ℕ} (α : PauliAxis) (i j k : Fin M) :
    Commute (pauliSite M α i) (pauliSite M α j * pauliSite M α k) := by
  rw [← siteOp_pauliMat, ← siteOp_pauliMat, ← siteOp_pauliMat]
  exact sub_eq_zero.mp (comm_siteOp_mul (pauliMat α) i j k)

private lemma pauliSite_mul_commute_mul {M : ℕ} (α : PauliAxis) (i l j k : Fin M) :
    Commute (pauliSite M α i * pauliSite M α l) (pauliSite M α j * pauliSite M α k) := by
  rw [← siteOp_pauliMat, ← siteOp_pauliMat, ← siteOp_pauliMat, ← siteOp_pauliMat]
  exact sub_eq_zero.mp (comm_siteOp_mul_mul (pauliMat α) i l j k)

/-- Symmetry of an Ising coupling gate under swapping its two qubit sites. -/
lemma isingGate_swap {M : ℕ} (α : PauliAxis) (j k : Fin M) (θ : ℝ) :
    isingGate α j k θ = isingGate α k j θ := by
  rw [isingGate_def, isingGate_def, (pauliSite_commute_same α j k).eq]

/-- Composition law for two-qubit Ising gates on the same axis and qubit pair. -/
lemma isingGate_add {M : ℕ} (α : PauliAxis) (j k : Fin M) (θ₁ θ₂ : ℝ) :
    isingGate α j k (θ₁ + θ₂) = isingGate α j k θ₁ * isingGate α j k θ₂ := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  rw [isingGate_def, isingGate_def, isingGate_def, ← NormedSpace.exp_add_of_commute]
  · congr 1; rw [← add_smul]; congr 1; push_cast; ring
  · exact ((Commute.refl (pauliSite M α j * pauliSite M α k)).smul_left _).smul_right _

/-- Every two-qubit Ising coupling gate is unitary. -/
theorem isingGate_mem_unitaryGroup {M : ℕ} (α : PauliAxis) (j k : Fin M) (θ : ℝ) :
    isingGate α j k θ ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ := by
  rw [isingGate_def]
  refine NumericalAnalysis.exp_mem_unitary_of_skew ?_
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    pauliSite_conjTranspose, pauliSite_conjTranspose, (pauliSite_commute_same α k j).eq]
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
    ← neg_smul, neg_mul]

/-- Any two rotation gates along the same Pauli axis commute. -/
lemma rotGate_commute_rotGate {M : ℕ} (α : PauliAxis) (j k : Fin M) (θ₁ θ₂ : ℝ) :
    Commute (rotGate α j θ₁) (rotGate α k θ₂) := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  rw [rotGate_def, rotGate_def]
  exact (((pauliSite_commute_same α j k).smul_left _).smul_right _).exp

/-- Any single-qubit rotation gate commutes with any Ising gate along the same Pauli axis. -/
lemma rotGate_commute_isingGate {M : ℕ} (α : PauliAxis) (i j k : Fin M) (θ₁ θ₂ : ℝ) :
    Commute (rotGate α i θ₁) (isingGate α j k θ₂) := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  rw [rotGate_def, isingGate_def]
  exact (((pauliSite_commute_mul α i j k).smul_left _).smul_right _).exp

/-- Any two Ising coupling gates along the same Pauli axis commute. -/
lemma isingGate_commute_isingGate {M : ℕ} (α : PauliAxis) (i l j k : Fin M) (θ₁ θ₂ : ℝ) :
    Commute (isingGate α i l θ₁) (isingGate α j k θ₂) := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  rw [isingGate_def, isingGate_def]
  exact (((pauliSite_mul_commute_mul α i l j k).smul_left _).smul_right _).exp

private lemma commute_list_sum_right {M : ℕ} {A : QubitMat M} {L : List (QubitMat M)}
    (h : ∀ B ∈ L, Commute A B) : Commute A L.sum := by
  induction L with
  | nil => simp
  | cons B t ih =>
    rw [List.sum_cons]
    exact (h B (by simp)).add_right (ih fun C hC ↦ h C (by simp [hC]))

private lemma commute_list_sum_left {M : ℕ} {L : List (QubitMat M)} {B : QubitMat M}
    (h : ∀ A ∈ L, Commute A B) : Commute L.sum B :=
  (commute_list_sum_right fun A hA ↦ (h A hA).symm).symm

private lemma exp_list_sum_of_commute {M : ℕ} {ι : Type*} (L : List ι) (f : ι → QubitMat M)
    (hcomm : ∀ a ∈ L, ∀ b ∈ L, Commute (f a) (f b)) :
    NormedSpace.exp (L.map f).sum = (L.map fun i ↦ NormedSpace.exp (f i)).prod := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons,
      NormedSpace.exp_add_of_commute, ih fun x hx y hy ↦ hcomm x (by simp [hx]) y (by simp [hy])]
    refine commute_list_sum_right fun B hB ↦ ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hB
    exact hcomm a (by simp) b (by simp [hb])

private lemma exp_nested_list_sum_of_commute {M : ℕ} {ι κ : Type*} (L₁ : List ι)
    (L₂ : ι → List κ) (f : ι → κ → QubitMat M)
    (hcomm : ∀ j₁ k₁ j₂ k₂, Commute (f j₁ k₁) (f j₂ k₂)) :
    NormedSpace.exp (L₁.map fun j ↦ ((L₂ j).map (f j)).sum).sum =
      (L₁.map fun j ↦ ((L₂ j).map fun k ↦ NormedSpace.exp (f j k)).prod).prod := by
  rw [exp_list_sum_of_commute]
  · exact congrArg List.prod (List.map_congr_left fun j _ ↦
      exp_list_sum_of_commute (L₂ j) (f j) fun k₁ _ k₂ _ ↦ hcomm j k₁ j k₂)
  · intro j₁ _ j₂ _
    refine commute_list_sum_left fun A hA ↦ commute_list_sum_right fun B hB ↦ ?_
    obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hA
    obtain ⟨k₂, _, rfl⟩ := List.mem_map.mp hB
    exact hcomm j₁ k₁ j₂ k₂

private lemma list_nodup_sum_toFinset {ι β : Type*} [DecidableEq ι] [AddCommMonoid β]
    {L : List ι} (hL : L.Nodup) (f : ι → β) :
    (∑ i ∈ L.toFinset, f i) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hL.1),
      List.map_cons, List.sum_cons, ih hL.2]

private lemma finset_sum_univ_eq_finRange_sum {M : ℕ} {β : Type*} [AddCommMonoid β]
    (f : Fin M → β) :
    (∑ i : Fin M, f i) = ((List.finRange M).map f).sum := by
  rw [← list_nodup_sum_toFinset (List.nodup_finRange M), List.toFinset_finRange]

private lemma finset_sum_filter_eq_finRange_filter_sum {M : ℕ} {β : Type*} [AddCommMonoid β]
    (p : Fin M → Bool) (f : Fin M → β) :
    (∑ i ∈ Finset.univ.filter (fun k ↦ p k = true), f i) =
      (((List.finRange M).filter p).map f).sum := by
  have hnd : ((List.finRange M).filter p).Nodup := (List.nodup_finRange M).filter p
  rw [← list_nodup_sum_toFinset hnd]; congr 1; ext i; simp

private lemma smul_axisComponent_split {M : ℕ} (α : PauliAxis) (a : SpinVec M ℝ)
    (C : InteractionTensor M) (h s : ℝ) :
    s • axisComponent α a C h =
      (∑ l : Fin M, (-Complex.I * (((2 * s * a α l) / 2 : ℝ) : ℂ)) • pauliSite M α l) +
        ∑ j : Fin M, ∑ k : Fin M,
          (-Complex.I * (((s * h * C α α j k) / 2 : ℝ) : ℂ)) •
            (pauliSite M α j * pauliSite M α k) := by
  have hax : axisComponent α a C h =
      (-Complex.I) • (∑ l : Fin M, (a α l : ℂ) • pauliSite M α l) +
        (-Complex.I * ((h / 2 : ℝ) : ℂ)) •
          ∑ j : Fin M, ∑ k : Fin M, (C α α j k : ℂ) • (pauliSite M α j * pauliSite M α k) := rfl
  have hreal : ∀ A : QubitMat M, s • A = (s : ℂ) • A := fun A ↦
    RCLike.real_smul_eq_coe_smul (K := ℂ) s A
  rw [hax, hreal, smul_add, smul_smul, smul_smul, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul]; congr 1; push_cast; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; push_cast; ring

private lemma commute_rot_sum_ising_nested {M : ℕ} (α : PauliAxis) (w₁ : Fin M → ℂ)
    (w₂ : Fin M → Fin M → ℂ) (L₂ : Fin M → List (Fin M)) :
    Commute ((List.finRange M).map fun l ↦ w₁ l • pauliSite M α l).sum
      ((List.finRange M).map fun j ↦
        ((L₂ j).map fun k ↦ w₂ j k • (pauliSite M α j * pauliSite M α k)).sum).sum := by
  refine commute_list_sum_left fun A hA ↦ commute_list_sum_right fun B hB ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB
  refine commute_list_sum_right fun D hD ↦ ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hD
  exact ((pauliSite_commute_mul α i j k).smul_left _).smul_right _

/-- Exact factorization of a scaled single-axis splitting exponential $e^{s\Omega^\alpha}$ into
single-qubit rotation gates and off-diagonal two-qubit Ising coupling gates for any strictly
pairwise interaction tensor. -/
theorem exp_smul_axisComponent_eq_prod {M : ℕ} (α : PauliAxis) (a : SpinVec M ℝ)
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C) (h s : ℝ) :
    NormedSpace.exp (s • axisComponent α a C h) =
      ((List.finRange M).map fun l ↦ rotGate α l (2 * s * a α l)).prod *
        ((List.finRange M).map fun j ↦
          (((List.finRange M).filter (· ≠ j)).map fun k ↦
            isingGate α j k (s * h * C α α j k)).prod).prod := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  let w₁ : Fin M → ℂ := fun l ↦ -Complex.I * (((2 * s * a α l) / 2 : ℝ) : ℂ)
  let w₂ : Fin M → Fin M → ℂ := fun j k ↦ -Complex.I * (((s * h * C α α j k) / 2 : ℝ) : ℂ)
  let f1 : Fin M → QubitMat M := fun l ↦ w₁ l • pauliSite M α l
  let f2 : Fin M → Fin M → QubitMat M := fun j k ↦ w₂ j k • (pauliSite M α j * pauliSite M α k)
  let g2 : Fin M → QubitMat M := fun j ↦ (((List.finRange M).filter (· ≠ j)).map (f2 j)).sum
  have hdiag : ∀ j : Fin M, (∑ k : Fin M, f2 j k) = g2 j := fun j ↦ by
    have hfilt : (∑ k : Fin M, f2 j k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ decide (k ≠ j) = true), f2 j k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [f2, w₂, hC α α k]
      · simp [hkj]
    rw [hfilt, finset_sum_filter_eq_finRange_filter_sum]
  have hsum : s • axisComponent α a C h =
      ((List.finRange M).map f1).sum + ((List.finRange M).map g2).sum := by
    rw [smul_axisComponent_split, finset_sum_univ_eq_finRange_sum f1,
      Finset.sum_congr rfl fun j _ ↦ hdiag j, finset_sum_univ_eq_finRange_sum g2]
  rw [hsum, NormedSpace.exp_add_of_commute (commute_rot_sum_ising_nested α w₁ w₂ _),
    exp_list_sum_of_commute _ f1 fun i _ l _ ↦
      ((pauliSite_commute_same α i l).smul_left _).smul_right _,
    exp_nested_list_sum_of_commute (List.finRange M) (fun j ↦ (List.finRange M).filter (· ≠ j)) f2
      fun j₁ k₁ j₂ k₂ ↦ ((pauliSite_mul_commute_mul α j₁ k₁ j₂ k₂).smul_left _).smul_right _]
  rfl

/-- Exact factorization of $e^{s\Omega^\alpha}$ for symmetric strictly pairwise couplings,
combining $(j, k)$ and $(k, j)$ pairs into upper-triangular Ising gates with doubled angles. -/
theorem exp_smul_axisComponent_eq_prod_symm {M : ℕ} (α : PauliAxis) (a : SpinVec M ℝ)
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C) (hsym : IsSymmetricCoupling C)
    (h s : ℝ) :
    NormedSpace.exp (s • axisComponent α a C h) =
      ((List.finRange M).map fun l ↦ rotGate α l (2 * s * a α l)).prod *
        ((List.finRange M).map fun j ↦
          (((List.finRange M).filter (j < ·)).map fun k ↦
            isingGate α j k (2 * s * h * C α α j k)).prod).prod := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  let w₁ : Fin M → ℂ := fun l ↦ -Complex.I * (((2 * s * a α l) / 2 : ℝ) : ℂ)
  let w₂ : Fin M → Fin M → ℂ := fun j k ↦ -Complex.I * (((s * h * C α α j k) / 2 : ℝ) : ℂ)
  let w₂d : Fin M → Fin M → ℂ := fun j k ↦ -Complex.I * (((2 * s * h * C α α j k) / 2 : ℝ) : ℂ)
  let f1 : Fin M → QubitMat M := fun l ↦ w₁ l • pauliSite M α l
  let f2 : Fin M → Fin M → QubitMat M := fun j k ↦ w₂ j k • (pauliSite M α j * pauliSite M α k)
  let f2d : Fin M → Fin M → QubitMat M := fun j k ↦ w₂d j k • (pauliSite M α j * pauliSite M α k)
  let g2d : Fin M → QubitMat M := fun j ↦ (((List.finRange M).filter (j < ·)).map (f2d j)).sum
  have hf2_symm : ∀ j k : Fin M, f2 k j = f2 j k := fun j k ↦ by
    have hCjk : C α α k j = C α α j k := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym α α) j) k
    simp only [f2, w₂, hCjk, (pauliSite_commute_same α k j).eq]
  have hf2_add : ∀ j k : Fin M, f2 j k + f2 j k = f2d j k := fun j k ↦ by
    simp only [f2, f2d, w₂, w₂d, ← add_smul]; congr 1; push_cast; ring
  have hupper : (∑ j : Fin M, ∑ k : Fin M, f2 j k) = ∑ j : Fin M, g2d j := by
    have hsplit : (∑ j : Fin M, ∑ k : Fin M, f2 j k) =
        (∑ j : Fin M, ∑ k : Fin M, if j < k then f2 j k else 0) +
          ∑ j : Fin M, ∑ k : Fin M, if k < j then f2 j k else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases lt_trichotomy j k with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt]
      · subst heq; simp [f2, w₂, hC α α j]
      · simp [hgt, lt_asymm hgt]
    have hswap : (∑ j : Fin M, ∑ k : Fin M, if k < j then f2 j k else 0) =
        ∑ j : Fin M, ∑ k : Fin M, if j < k then f2 j k else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        split_ifs <;> simp [hf2_symm]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hfilt : (∑ k : Fin M, ((if j < k then f2 j k else 0) + (if j < k then f2 j k else 0))) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ decide (j < k) = true), f2d j k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hlt : j < k <;> simp [hlt, hf2_add]
    rw [hfilt, finset_sum_filter_eq_finRange_filter_sum]
  have hsum : s • axisComponent α a C h =
      ((List.finRange M).map f1).sum + ((List.finRange M).map g2d).sum := by
    rw [smul_axisComponent_split, finset_sum_univ_eq_finRange_sum f1, hupper,
      finset_sum_univ_eq_finRange_sum g2d]
  rw [hsum, NormedSpace.exp_add_of_commute (commute_rot_sum_ising_nested α w₁ w₂d _),
    exp_list_sum_of_commute _ f1 fun i _ l _ ↦
      ((pauliSite_commute_same α i l).smul_left _).smul_right _,
    exp_nested_list_sum_of_commute (List.finRange M) (fun j ↦ (List.finRange M).filter (j < ·)) f2d
      fun j₁ k₁ j₂ k₂ ↦ ((pauliSite_mul_commute_mul α j₁ k₁ j₂ k₂).smul_left _).smul_right _]
  rfl

/-! ### 2. Elementary Gate Decompositions for Ising Coupling Gates -/

/-- Computational-basis bitstring permutation implementing $\mathrm{CNOT}_{j,k}$: flips target
bit $k$ iff control bit $j$ is `true`. Bijectivity holds for distinct qubits $j \neq k$. -/
def cnotPerm {M : ℕ} (j k : Fin M) (hjk : j ≠ k) : Equiv.Perm (Fin M → Bool) where
  toFun b := if b j then Function.update b k (!b k) else b
  invFun b := if b j then Function.update b k (!b k) else b
  left_inv b := by
    by_cases hbj : b j = true
    · simp [hbj, Function.update_of_ne hjk]
    · simp [hbj]
  right_inv b := by
    by_cases hbj : b j = true
    · simp [hbj, Function.update_of_ne hjk]
    · simp [hbj]

/-- Explicit evaluation formula for `cnotPerm`. -/
lemma cnotPerm_apply {M : ℕ} (j k : Fin M) (hjk : j ≠ k) (b : Fin M → Bool) :
    cnotPerm j k hjk b = if b j then Function.update b k (!b k) else b := rfl

@[simp] lemma cnotPerm_symm {M : ℕ} (j k : Fin M) (hjk : j ≠ k) :
    (cnotPerm j k hjk).symm = cnotPerm j k hjk := rfl

@[simp] lemma cnotPerm_involutive {M : ℕ} (j k : Fin M) (hjk : j ≠ k) (b : Fin M → Bool) :
    cnotPerm j k hjk (cnotPerm j k hjk b) = b :=
  (cnotPerm j k hjk).left_inv b

private lemma cnotPerm_eq_iff {M : ℕ} (j k : Fin M) (hjk : j ≠ k) (a b : Fin M → Bool) :
    a = cnotPerm j k hjk b ↔ b = cnotPerm j k hjk a := by
  constructor <;> rintro rfl <;> exact (cnotPerm_involutive j k hjk _).symm

/-- Two-qubit controlled-NOT gate $\mathrm{CNOT}_{j,k}$ with control qubit $j$ and target
qubit $k$ ($j \neq k$). -/
def cnotGate {M : ℕ} (j k : Fin M) (hjk : j ≠ k) : QubitMat M :=
  Matrix.of fun a b ↦ if a = cnotPerm j k hjk b then 1 else 0

/-- Definitional formula for `cnotGate`. -/
lemma cnotGate_def {M : ℕ} (j k : Fin M) (hjk : j ≠ k) :
    cnotGate j k hjk = Matrix.of fun a b ↦ if a = cnotPerm j k hjk b then 1 else 0 := rfl

@[simp] lemma cnotGate_apply {M : ℕ} (j k : Fin M) (hjk : j ≠ k) (a b : Fin M → Bool) :
    cnotGate j k hjk a b = if a = cnotPerm j k hjk b then 1 else 0 := rfl

/-- The $\mathrm{CNOT}_{j,k}$ gate is Hermitian. -/
@[simp] theorem cnotGate_conjTranspose {M : ℕ} (j k : Fin M) (hjk : j ≠ k) :
    (cnotGate j k hjk)ᴴ = cnotGate j k hjk := by
  ext a b
  simp only [Matrix.conjTranspose_apply, cnotGate_apply, cnotPerm_eq_iff j k hjk b a]
  split_ifs <;> simp

/-- The $\mathrm{CNOT}_{j,k}$ gate is an involution: $\mathrm{CNOT}_{j,k}^2 = I$. -/
@[simp] theorem cnotGate_mul_self {M : ℕ} (j k : Fin M) (hjk : j ≠ k) :
    cnotGate j k hjk * cnotGate j k hjk = 1 := by
  ext a b; rw [Matrix.mul_apply]
  simp only [cnotGate_apply, cnotPerm_eq_iff j k hjk a, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, (cnotPerm j k hjk).injective.eq_iff,
    Matrix.one_apply]

/-- Every $\mathrm{CNOT}_{j,k}$ gate belongs to the unitary group $\mathrm{U}(2^M)$. -/
theorem cnotGate_mem_unitaryGroup {M : ℕ} (j k : Fin M) (hjk : j ≠ k) :
    cnotGate j k hjk ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cnotGate_conjTranspose,
    cnotGate_mul_self]

/-- Conjugation of an arbitrary $M$-qubit matrix by $\mathrm{CNOT}_{j,k}$ acts entrywise by
applying `cnotPerm j k hjk` to both row and column bitstrings. -/
lemma cnotGate_conj_apply {M : ℕ} (j k : Fin M) (hjk : j ≠ k) (A : QubitMat M)
    (a b : Fin M → Bool) :
    (cnotGate j k hjk * A * cnotGate j k hjk) a b =
      A (cnotPerm j k hjk a) (cnotPerm j k hjk b) := by
  have hleft : ∀ x y : Fin M → Bool, (cnotGate j k hjk * A) x y = A (cnotPerm j k hjk x) y := by
    intro x y; rw [Matrix.mul_apply]
    simp only [cnotGate_apply, cnotPerm_eq_iff j k hjk x, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]
  simp only [hleft, cnotGate_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Single-qubit diagonal phase gate $P(\varphi)_k = \mathrm{diag}(1, e^{i\varphi})_k$ acting on
qubit $k$. -/
noncomputable def phaseGate {M : ℕ} (k : Fin M) (φ : ℝ) : QubitMat M :=
  siteOp k (Matrix.diagonal ![1, Complex.exp (Complex.I * (φ : ℂ))])

/-- Definitional formula for `phaseGate`. -/
lemma phaseGate_def {M : ℕ} (k : Fin M) (φ : ℝ) :
    phaseGate k φ = siteOp k (Matrix.diagonal ![1, Complex.exp (Complex.I * (φ : ℂ))]) := rfl

@[simp] lemma phaseGate_zero {M : ℕ} (k : Fin M) : phaseGate k 0 = 1 := by
  rw [phaseGate_def]
  have hdiag : Matrix.diagonal ![1, Complex.exp (Complex.I * ((0 : ℝ) : ℂ))] =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, siteOp_one]

/-- Composition law for single-qubit phase gates on the same qubit. -/
lemma phaseGate_add {M : ℕ} (k : Fin M) (φ₁ φ₂ : ℝ) :
    phaseGate k (φ₁ + φ₂) = phaseGate k φ₁ * phaseGate k φ₂ := by
  rw [phaseGate_def, phaseGate_def, phaseGate_def, siteOp_mul_same]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add, mul_add]

/-- Conjugate transpose of a phase gate negates the phase angle: $P(\varphi)_k^\dagger =
P(-\varphi)_k$. -/
lemma phaseGate_conjTranspose {M : ℕ} (k : Fin M) (φ : ℝ) :
    (phaseGate k φ)ᴴ = phaseGate k (-φ) := by
  rw [phaseGate_def, phaseGate_def, siteOp_conjTranspose]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, ← Complex.exp_conj]

/-- Every single-qubit phase gate is unitary. -/
theorem phaseGate_mem_unitaryGroup {M : ℕ} (k : Fin M) (φ : ℝ) :
    phaseGate k φ ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseGate_conjTranspose,
    ← phaseGate_add, add_neg_cancel, phaseGate_zero]

/-- Phase gate at angle $\pi$ equals the Pauli-$Z$ gate: $P(\pi)_k = Z_k$. -/
lemma phaseGate_pi {M : ℕ} (k : Fin M) : phaseGate k Real.pi = pauliSite M .Z k := by
  rw [phaseGate_def, ← siteOp_pauliMat]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm Complex.I]

/-- Phase gates acting on distinct qubits commute. -/
lemma phaseGate_comm_of_ne {M : ℕ} {j k : Fin M} (hjk : j ≠ k) (φ₁ φ₂ : ℝ) :
    phaseGate j φ₁ * phaseGate k φ₂ = phaseGate k φ₂ * phaseGate j φ₁ := by
  rw [phaseGate_def, phaseGate_def]
  exact siteOp_mul_comm_of_ne hjk _ _

private lemma pauliSite_mul_apply_of_ne {M : ℕ} (α : PauliAxis) {j k : Fin M} (hjk : j ≠ k)
    (a b : Fin M → Bool) :
    (pauliSite M α j * pauliSite M α k) a b =
      if ∀ i, i ≠ j → i ≠ k → a i = b i then
        pauliMat α (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j)) *
          pauliMat α (finTwoEquiv.symm (a k)) (finTwoEquiv.symm (b k))
      else 0 := by
  classical
  rw [← siteOp_pauliMat, ← siteOp_pauliMat, siteOp_eq_tensorOp, siteOp_eq_tensorOp, tensorOp_mul,
    tensorOp_apply]
  split_ifs with h
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
    have hrest : (∏ i ∈ (Finset.univ.erase j).erase k,
        ((if i = j then pauliMat α else 1) * (if i = k then pauliMat α else 1))
          (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [h i hij hik]; simp [hij, hik]
    rw [hrest]; simp [hjk, hjk.symm]
  · push Not at h; obtain ⟨i, hij, hik, hab⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [hij, hik, Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hab)])

/-- Conjugating $X_j$ by $\mathrm{CNOT}_{j,k}$ yields $X_j X_k$. -/
theorem cnotGate_conj_pauliSite_X {M : ℕ} {j k : Fin M} (hjk : j ≠ k) :
    cnotGate j k hjk * pauliSite M .X j * cnotGate j k hjk =
      pauliSite M .X j * pauliSite M .X k := by
  ext a b
  rw [cnotGate_conj_apply, pauliSite_mul_apply_of_ne .X hjk, ← siteOp_pauliMat,
    siteOp_apply_eq_ite]
  have hX : ∀ x y : Bool, pauliMat .X (finTwoEquiv.symm x) (finTwoEquiv.symm y) =
      if x = !y then 1 else 0 := fun x y ↦ by cases x <;> cases y <;> simp [finTwoEquiv]
  have hcj : ∀ x : Fin M → Bool, cnotPerm j k hjk x j = x j := fun x ↦ by
    rw [cnotPerm_apply]; by_cases hxj : x j = true <;> simp [hxj, Function.update_of_ne hjk]
  have hci : ∀ (x : Fin M → Bool) (i : Fin M), i ≠ k → cnotPerm j k hjk x i = x i := fun x i hi ↦ by
    rw [cnotPerm_apply]; by_cases hxj : x j = true <;> simp [hxj, Function.update_of_ne hi]
  have hck : ∀ x : Fin M → Bool, cnotPerm j k hjk x k = if x j then !x k else x k := fun x ↦ by
    rw [cnotPerm_apply]; by_cases hxj : x j = true <;> simp [hxj]
  simp only [hX]
  have hL1 :
      (if ∀ i, i ≠ j → cnotPerm j k hjk a i = cnotPerm j k hjk b i then
        if cnotPerm j k hjk a j = !cnotPerm j k hjk b j then (1 : ℂ) else 0
      else 0) =
      if (∀ i, i ≠ j → cnotPerm j k hjk a i = cnotPerm j k hjk b i) ∧
        cnotPerm j k hjk a j = !cnotPerm j k hjk b j then 1 else 0 := by
    split_ifs <;> simp_all
  have hR1 :
      (if ∀ i, i ≠ j → i ≠ k → a i = b i then
        (if a j = !b j then (1 : ℂ) else 0) * (if a k = !b k then 1 else 0)
      else 0) =
      if (∀ i, i ≠ j → i ≠ k → a i = b i) ∧ a j = !b j ∧ a k = !b k then 1 else 0 := by
    split_ifs <;> simp_all
  have hiff :
      ((∀ i, i ≠ j → cnotPerm j k hjk a i = cnotPerm j k hjk b i) ∧
        cnotPerm j k hjk a j = !cnotPerm j k hjk b j) ↔
      ((∀ i, i ≠ j → i ≠ k → a i = b i) ∧ a j = !b j ∧ a k = !b k) := by
    constructor
    · rintro ⟨hall, hj⟩
      rw [hcj, hcj] at hj
      refine ⟨fun i hij hik ↦ by simpa [hci a i hik, hci b i hik] using hall i hij, hj, ?_⟩
      have hk' := hall k hjk.symm
      rw [hck, hck, hj] at hk'
      cases hb : b j <;> cases ha : a k <;> cases hbk : b k <;> simp_all
    · rintro ⟨hall, hj, hk⟩
      refine ⟨fun i hij ↦ ?_, by rw [hcj, hcj]; exact hj⟩
      by_cases hik : i = k
      · rw [hik, hck, hck, hj, hk]; cases b j <;> cases b k <;> simp
      · rw [hci a i hik, hci b i hik]; exact hall i hij hik
  rw [hL1, hR1]; simp only [hiff]

/-- Conjugating $Z_k$ by $\mathrm{CNOT}_{j,k}$ yields $Z_j Z_k$. -/
theorem cnotGate_conj_pauliSite_Z {M : ℕ} {j k : Fin M} (hjk : j ≠ k) :
    cnotGate j k hjk * pauliSite M .Z k * cnotGate j k hjk =
      pauliSite M .Z j * pauliSite M .Z k := by
  ext a b
  rw [cnotGate_conj_apply, pauliSite_mul_apply_of_ne .Z hjk, ← siteOp_pauliMat,
    siteOp_apply_eq_ite]
  have hZ : ∀ x y : Bool, pauliMat .Z (finTwoEquiv.symm x) (finTwoEquiv.symm y) =
      if x = y then (if x then -1 else 1) else 0 := fun x y ↦ by
    cases x <;> cases y <;> simp [finTwoEquiv]
  simp only [hZ]
  by_cases hab : a = b
  · subst hab
    have hck : cnotPerm j k hjk a k = if a j then !a k else a k := by
      rw [cnotPerm_apply]; by_cases haj : a j = true <;> simp [haj]
    simp only [implies_true, ↓reduceIte, hck]
    cases a j <;> cases a k <;> simp
  · have hlhs :
        (if ∀ i, i ≠ k → cnotPerm j k hjk a i = cnotPerm j k hjk b i then
          if cnotPerm j k hjk a k = cnotPerm j k hjk b k then
            if cnotPerm j k hjk a k = true then (-1 : ℂ) else 1
          else 0
        else 0) = 0 := by
      by_cases h1 : ∀ i, i ≠ k → cnotPerm j k hjk a i = cnotPerm j k hjk b i
      · have h2 : cnotPerm j k hjk a k ≠ cnotPerm j k hjk b k := fun h2 ↦
          hab ((cnotPerm j k hjk).injective
            (funext fun i ↦ if hik : i = k then hik ▸ h2 else h1 i hik))
        simp [h2]
      · simp [h1]
    have hrhs :
        (if ∀ i, i ≠ j → i ≠ k → a i = b i then
          (if a j = b j then if a j = true then (-1 : ℂ) else 1 else 0) *
            (if a k = b k then if a k = true then (-1 : ℂ) else 1 else 0)
        else 0) = 0 := by
      by_cases h1 : ∀ i, i ≠ j → i ≠ k → a i = b i
      · by_cases hj : a j = b j
        · have hk : a k ≠ b k := fun hk ↦ hab (funext fun i ↦
            if hij : i = j then hij ▸ hj else if hik : i = k then hik ▸ hk else h1 i hij hik)
          simp [hj, hk]
        · simp [hj]
      · simp [h1]
    rw [hlhs, hrhs]

/-- Conjugating $X_k$ by $P(\pi/2)_k$ yields $Y_k$: $P(\pi/2)_k X_k P(-\pi/2)_k = Y_k$. -/
theorem phaseGate_pi_div_two_conj_pauliSite_X {M : ℕ} (k : Fin M) :
    phaseGate k (Real.pi / 2) * pauliSite M .X k * phaseGate k (-(Real.pi / 2)) =
      pauliSite M .Y k := by
  rw [phaseGate_def, phaseGate_def, ← siteOp_pauliMat, ← siteOp_pauliMat,
    siteOp_mul_same, siteOp_mul_same]
  have hp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_mul_I]
    simp
  have hm : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2))) = -Complex.I := by
    rw [show -(Complex.I * ((Real.pi : ℂ) / 2)) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hm]

private lemma exp_conj_of_inv {M : ℕ} {U V A : QubitMat M}
    (hUV : U * V = 1) (hVU : V * U = 1) :
    NormedSpace.exp (U * A * V) = U * NormedSpace.exp A * V := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  let u : (QubitMat M)ˣ := ⟨U, V, hUV, hVU⟩
  simpa [u] using NormedSpace.exp_units_conj u A

/-- Exact two-qubit circuit decomposition for the $XX$ Ising coupling gate:
$R_{xx}(\theta)_{j,k} = \mathrm{CNOT}_{j,k}\, R_x(\theta)_j\, \mathrm{CNOT}_{j,k}$. -/
theorem isingGate_XX_eq_cnot_rx_cnot {M : ℕ} {j k : Fin M} (hjk : j ≠ k) (θ : ℝ) :
    isingGate .X j k θ = cnotGate j k hjk * rotGate .X j θ * cnotGate j k hjk := by
  rw [isingGate_def, rotGate_def, ← cnotGate_conj_pauliSite_X hjk,
    ← exp_conj_of_inv (cnotGate_mul_self j k hjk) (cnotGate_mul_self j k hjk)]
  congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Exact two-qubit circuit decomposition for the $ZZ$ Ising coupling gate:
$R_{zz}(\theta)_{j,k} = \mathrm{CNOT}_{j,k}\, R_z(\theta)_k\, \mathrm{CNOT}_{j,k}$. -/
theorem isingGate_ZZ_eq_cnot_rz_cnot {M : ℕ} {j k : Fin M} (hjk : j ≠ k) (θ : ℝ) :
    isingGate .Z j k θ = cnotGate j k hjk * rotGate .Z k θ * cnotGate j k hjk := by
  rw [isingGate_def, rotGate_def, ← cnotGate_conj_pauliSite_Z hjk,
    ← exp_conj_of_inv (cnotGate_mul_self j k hjk) (cnotGate_mul_self j k hjk)]
  congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Exact repaired two-qubit circuit decomposition for the $YY$ Ising coupling gate:
$R_{yy}(\theta)_{j,k} = (P(\pi/2)_j P(\pi/2)_k)\, \mathrm{CNOT}_{j,k}\, R_x(\theta)_j\,
\mathrm{CNOT}_{j,k}\, (P(-\pi/2)_j P(-\pi/2)_k)$. -/
theorem isingGate_YY_eq_repaired_circuit {M : ℕ} {j k : Fin M} (hjk : j ≠ k) (θ : ℝ) :
    isingGate .Y j k θ =
      (phaseGate j (Real.pi / 2) * phaseGate k (Real.pi / 2)) *
        cnotGate j k hjk * rotGate .X j θ * cnotGate j k hjk *
        (phaseGate j (-(Real.pi / 2)) * phaseGate k (-(Real.pi / 2))) := by
  let Pj := phaseGate j (Real.pi / 2)
  let Pk := phaseGate k (Real.pi / 2)
  let Qj := phaseGate j (-(Real.pi / 2))
  let Qk := phaseGate k (-(Real.pi / 2))
  have hPQ : (Pj * Pk) * (Qj * Qk) = 1 := by
    calc
      (Pj * Pk) * (Qj * Qk) = (Pj * Qj) * (Pk * Qk) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pk Qj Qk, phaseGate_comm_of_ne hjk.symm, Matrix.mul_assoc]
      _ = 1 := by simp only [Pj, Pk, Qj, Qk, ← phaseGate_add, add_neg_cancel, phaseGate_zero,
        Matrix.mul_one]
  have hQP : (Qj * Qk) * (Pj * Pk) = 1 := by
    calc
      (Qj * Qk) * (Pj * Pk) = (Qj * Pj) * (Qk * Pk) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Qk Pj Pk, phaseGate_comm_of_ne hjk.symm, Matrix.mul_assoc]
      _ = 1 := by simp only [Pj, Pk, Qj, Qk, ← phaseGate_add, neg_add_cancel, phaseGate_zero,
        Matrix.mul_one]
  have hcomm_kX : Pk * pauliSite M .X j = pauliSite M .X j * Pk := by
    dsimp only [Pk]; rw [phaseGate_def, ← siteOp_pauliMat]; exact siteOp_mul_comm_of_ne hjk.symm _ _
  have hcomm_jX : Qj * pauliSite M .X k = pauliSite M .X k * Qj := by
    dsimp only [Qj]; rw [phaseGate_def, ← siteOp_pauliMat]; exact siteOp_mul_comm_of_ne hjk _ _
  have hconj : (Pj * Pk) * (pauliSite M .X j * pauliSite M .X k) * (Qj * Qk) =
      pauliSite M .Y j * pauliSite M .Y k := by
    have hmid : Pk * (pauliSite M .X j * (pauliSite M .X k * (Qj * Qk))) =
        pauliSite M .X j * (Qj * (Pk * (pauliSite M .X k * Qk))) := by
      calc
        Pk * (pauliSite M .X j * (pauliSite M .X k * (Qj * Qk)))
            = (Pk * pauliSite M .X j) * ((pauliSite M .X k * Qj) * Qk) := by
          simp only [Matrix.mul_assoc]
        _ = (pauliSite M .X j * Pk) * ((Qj * pauliSite M .X k) * Qk) := by
          rw [hcomm_kX, hcomm_jX]
        _ = pauliSite M .X j * ((Pk * Qj) * (pauliSite M .X k * Qk)) := by
          simp only [Matrix.mul_assoc]
        _ = pauliSite M .X j * ((Qj * Pk) * (pauliSite M .X k * Qk)) := by
          rw [phaseGate_comm_of_ne hjk.symm]
        _ = pauliSite M .X j * (Qj * (Pk * (pauliSite M .X k * Qk))) := by
          simp only [Matrix.mul_assoc]
    calc
      (Pj * Pk) * (pauliSite M .X j * pauliSite M .X k) * (Qj * Qk)
          = Pj * (Pk * (pauliSite M .X j * (pauliSite M .X k * (Qj * Qk)))) := by
        simp only [Matrix.mul_assoc]
      _ = (Pj * pauliSite M .X j * Qj) * (Pk * pauliSite M .X k * Qk) := by
        rw [hmid]; simp only [Matrix.mul_assoc]
      _ = pauliSite M .Y j * pauliSite M .Y k := by
        rw [phaseGate_pi_div_two_conj_pauliSite_X j, phaseGate_pi_div_two_conj_pauliSite_X k]
  calc
    isingGate .Y j k θ = (Pj * Pk) * isingGate .X j k θ * (Qj * Qk) := by
      rw [isingGate_def, isingGate_def, ← hconj, ← exp_conj_of_inv hPQ hQP]
      congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = (Pj * Pk) * cnotGate j k hjk * rotGate .X j θ * cnotGate j k hjk * (Qj * Qk) := by
      rw [isingGate_XX_eq_cnot_rx_cnot hjk θ]; simp only [Matrix.mul_assoc]

/-- Single-qubit-phase-dressed $R_{xx}(\theta)$ gate composition applying $P(\pi/2)$ on qubit
$k$ only on both sides: $P(\pi/2)_k\, \mathrm{CNOT}_{j,k}\, R_x(\theta)_j\, \mathrm{CNOT}_{j,k}\,
P(\pi/2)_k$. -/
noncomputable def fig2PrintedRyyCircuit {M : ℕ} {j k : Fin M} (hjk : j ≠ k) (θ : ℝ) :
    QubitMat M :=
  phaseGate k (Real.pi / 2) * cnotGate j k hjk * rotGate .X j θ * cnotGate j k hjk *
    phaseGate k (Real.pi / 2)

/-- Definitional formula for `fig2PrintedRyyCircuit`. -/
lemma fig2PrintedRyyCircuit_def {M : ℕ} {j k : Fin M} (hjk : j ≠ k) (θ : ℝ) :
    fig2PrintedRyyCircuit hjk θ =
      phaseGate k (Real.pi / 2) * cnotGate j k hjk * rotGate .X j θ * cnotGate j k hjk *
        phaseGate k (Real.pi / 2) := rfl

/-- At $\theta = 0$, the single-qubit-phase-dressed circuit `fig2PrintedRyyCircuit` evaluates to
$Z_k$. -/
theorem fig2PrintedRyyCircuit_zero {M : ℕ} {j k : Fin M} (hjk : j ≠ k) :
    fig2PrintedRyyCircuit hjk 0 = pauliSite M .Z k := by
  rw [fig2PrintedRyyCircuit_def, rotGate_zero, Matrix.mul_one,
    Matrix.mul_assoc (phaseGate k (Real.pi / 2)) (cnotGate j k hjk) (cnotGate j k hjk),
    cnotGate_mul_self, Matrix.mul_one, ← phaseGate_add, add_halves, phaseGate_pi]

/-- At $\theta = 0$, `fig2PrintedRyyCircuit` differs from the identity gate $R_{yy}(0) = I$. -/
theorem fig2PrintedRyyCircuit_zero_ne_isingGate_zero {M : ℕ} {j k : Fin M} (hjk : j ≠ k) :
    fig2PrintedRyyCircuit hjk 0 ≠ isingGate .Y j k 0 := by
  rw [fig2PrintedRyyCircuit_zero, isingGate_zero]
  intro heq
  have hentry := congrFun (congrFun heq (fun _ ↦ true)) (fun _ ↦ true)
  rw [← siteOp_pauliMat, siteOp_apply_eq_ite] at hentry
  simp [finTwoEquiv] at hentry
  norm_num at hentry

/-! ### 3. Distance-Grouped Parallel Edge Schedule -/

/-- Ordered pair $(j, k)$ of distinct qubits with $j < k$, representing an undirected coupling
edge $\{j, k\}$ on $M$ qubits. -/
abbrev SymPair (M : ℕ) := { p : Fin M × Fin M // p.1 < p.2 }

/-- There are $M (M - 1) / 2$ unordered pairs of distinct qubits on $M$ spins. -/
theorem card_symPair (M : ℕ) : Fintype.card (SymPair M) = M * (M - 1) / 2 := by
  have hbij : 2 * Fintype.card (SymPair M) = M * (M - 1) := by
    have hoff : (Finset.univ : Finset (Fin M)).offDiag.card = M * (M - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one]
    rw [← hoff]
    let Slt : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 < p.2
    let Sgt : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.2 < p.1
    have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : (Finset.univ : Finset (Fin M)).offDiag = Slt ∪ Sgt := by
      ext ⟨j, k⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, Slt, Sgt, ne_iff_lt_or_gt]
    have hcard_eq : Slt.card = Sgt.card :=
      Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), by
          simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp, rfl⟩)
    have hsym_card : Fintype.card (SymPair M) = Slt.card := Fintype.card_subtype _
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq, hsym_card, two_mul]
  omega

/-- Number of parallel two-qubit coupling layers in the distance-grouped schedule for $M$
fully-connected qubits: $0$ for $M = 0$, and $(M - 1) + \lfloor(M - 1)/2\rfloor$ for $M \ge 1$. -/
def distanceScheduleCouplingDepth (M : ℕ) : ℕ :=
  if M = 0 then 0 else (M - 1) + (M - 1) / 2

/-- Definitional formula for `distanceScheduleCouplingDepth`. -/
lemma distanceScheduleCouplingDepth_def (M : ℕ) :
    distanceScheduleCouplingDepth M = if M = 0 then 0 else (M - 1) + (M - 1) / 2 := rfl

/-- For even $M = 2k$ ($k \ge 1$), the distance-grouped schedule uses $3k - 2 = 3M/2 - 2$
parallel coupling layers. -/
theorem distanceScheduleCouplingDepth_even {k : ℕ} (hk : 1 ≤ k) :
    distanceScheduleCouplingDepth (2 * k) = 3 * k - 2 := by
  rw [distanceScheduleCouplingDepth_def]
  simp only [show 2 * k ≠ 0 by omega, ↓reduceIte]; omega

/-- For odd $M = 2k + 1$, the distance-grouped schedule uses $3k = (3M - 3)/2$ parallel
coupling layers. -/
theorem distanceScheduleCouplingDepth_odd (k : ℕ) :
    distanceScheduleCouplingDepth (2 * k + 1) = 3 * k := by
  rw [distanceScheduleCouplingDepth_def]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega

/-- Parallel coupling layer assigned to an edge $p = (j, k)$ ($j < k$) in the distance-grouped
schedule: edges at distance $d = k - j \le \lfloor(M-1)/2\rfloor$ split into two matchings by
parity of $\lfloor j / d \rfloor$, while edges at distance $d > \lfloor(M-1)/2\rfloor$ form a
single matching layer per distance. -/
def distanceScheduleLayer (M : ℕ) (p : SymPair M) : Fin (distanceScheduleCouplingDepth M) :=
  let j := p.1.1.val
  let k := p.1.2.val
  let d := k - j
  let h := (M - 1) / 2
  ⟨if d ≤ h then 2 * (d - 1) + (j / d) % 2 else d + h - 1, by
    have hj : j < k := p.2
    have hk : k < M := p.1.2.isLt
    rw [distanceScheduleCouplingDepth_def]
    split_ifs <;> omega⟩

/-- Two distinct edges assigned to the same distance-grouped layer share no qubit endpoints, so
their two-qubit coupling gates execute in parallel. -/
theorem distanceScheduleLayer_disjoint (M : ℕ) {p q : SymPair M} (hpq : p ≠ q)
    (hl : distanceScheduleLayer M p = distanceScheduleLayer M q) :
    p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 := by
  have hval := congrArg Fin.val hl
  simp only [distanceScheduleLayer] at hval
  set j₁ := p.1.1.val
  set k₁ := p.1.2.val
  set j₂ := q.1.1.val
  set k₂ := q.1.2.val
  set d₁ := k₁ - j₁
  set d₂ := k₂ - j₂
  set h := (M - 1) / 2
  have hp : j₁ < k₁ := p.2
  have hq : j₂ < k₂ := q.2
  have hk₁ : k₁ < M := p.1.2.isLt
  have hk₂ : k₂ < M := q.1.2.isLt
  have hne : j₁ ≠ j₂ ∨ k₁ ≠ k₂ := by
    by_contra hc; push Not at hc
    exact hpq (Subtype.ext (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2)))
  split_ifs at hval with h1 h2 h2
  · have hd : d₁ = d₂ := by omega
    rw [← hd] at hval
    have hpar : (j₁ / d₁) % 2 = (j₂ / d₁) % 2 := by omega
    have hd_pos : 0 < d₁ := by omega
    have hjne : j₁ ≠ j₂ := by omega
    have hkne : k₁ ≠ k₂ := by omega
    have h12 : k₁ ≠ j₂ := fun heq ↦ by
      have hdiv : j₂ / d₁ = j₁ / d₁ + 1 := by
        rw [show j₂ = j₁ + d₁ by omega, Nat.add_div_right _ hd_pos]
      omega
    have h21 : k₂ ≠ j₁ := fun heq ↦ by
      have hdiv : j₁ / d₁ = j₂ / d₁ + 1 := by
        rw [show j₁ = j₂ + d₁ by omega, Nat.add_div_right _ hd_pos]
      omega
    exact ⟨fun e ↦ hjne (congrArg Fin.val e), fun e ↦ h21 (congrArg Fin.val e).symm,
      fun e ↦ h12 (congrArg Fin.val e), fun e ↦ hkne (congrArg Fin.val e)⟩
  · omega
  · omega
  · have hd : d₁ = d₂ := by omega
    have hjne : j₁ ≠ j₂ := by omega
    have hkne : k₁ ≠ k₂ := by omega
    have h12 : k₁ ≠ j₂ := by omega
    have h21 : k₂ ≠ j₁ := by omega
    exact ⟨fun e ↦ hjne (congrArg Fin.val e), fun e ↦ h21 (congrArg Fin.val e).symm,
      fun e ↦ h12 (congrArg Fin.val e), fun e ↦ hkne (congrArg Fin.val e)⟩

/-- Every layer of the distance-grouped schedule is inhabited by at least one edge. -/
theorem distanceScheduleLayer_surjective (M : ℕ) :
    Function.Surjective (distanceScheduleLayer M) := by
  intro ⟨L, hL⟩
  rw [distanceScheduleCouplingDepth_def] at hL
  by_cases hM : M = 0
  · simp [hM] at hL
  · simp only [hM, ↓reduceIte] at hL
    set h := (M - 1) / 2
    by_cases hLh : L < 2 * h
    · set d := L / 2 + 1
      have hd_pos : 0 < d := by omega
      rcases Nat.mod_two_eq_zero_or_one L with hmod | hmod
      · refine ⟨⟨(⟨0, by omega⟩, ⟨d, by omega⟩), show 0 < d by omega⟩, Fin.ext ?_⟩
        dsimp only [distanceScheduleLayer]
        rw [Nat.sub_zero, Nat.zero_div, Nat.zero_mod]
        split_ifs <;> omega
      · refine ⟨⟨(⟨d, by omega⟩, ⟨2 * d, by omega⟩), show d < 2 * d by omega⟩, Fin.ext ?_⟩
        dsimp only [distanceScheduleLayer]
        rw [show 2 * d - d = d by omega, Nat.div_self hd_pos]
        split_ifs <;> omega
    · set d := L - h + 1
      refine ⟨⟨(⟨0, by omega⟩, ⟨d, by omega⟩), show 0 < d by omega⟩, Fin.ext ?_⟩
      dsimp only [distanceScheduleLayer]
      rw [Nat.sub_zero]
      split_ifs <;> omega

/-- Product of all Ising coupling gates assigned to a single parallel layer `layer` of the
distance-grouped schedule. -/
noncomputable def distanceScheduleLayerOp {M : ℕ} (α : PauliAxis) (C : InteractionTensor M)
    (h s : ℝ) (layer : Fin (distanceScheduleCouplingDepth M)) : QubitMat M :=
  (((List.finRange M).flatMap fun j ↦
    ((List.finRange M).filter fun k ↦
      if hjk : j < k then decide (distanceScheduleLayer M ⟨(j, k), hjk⟩ = layer) else false).map
      fun k ↦ isingGate α j k (2 * s * h * C α α j k))).prod

/-- Definitional formula for `distanceScheduleLayerOp`. -/
lemma distanceScheduleLayerOp_def {M : ℕ} (α : PauliAxis) (C : InteractionTensor M)
    (h s : ℝ) (layer : Fin (distanceScheduleCouplingDepth M)) :
    distanceScheduleLayerOp α C h s layer =
      (((List.finRange M).flatMap fun j ↦
        ((List.finRange M).filter fun k ↦
          if hjk : j < k then decide (distanceScheduleLayer M ⟨(j, k), hjk⟩ = layer) else false).map
          fun k ↦ isingGate α j k (2 * s * h * C α α j k))).prod := rfl

private lemma list_prod_flatMap {α β : Type*} [Monoid β] (L : List α) (f : α → List β) :
    (L.flatMap f).prod = (L.map fun x ↦ (f x).prod).prod := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- Exact single-component exponential implemented by one single-qubit rotation layer followed by
the `distanceScheduleCouplingDepth M` parallel coupling layers of the distance-grouped schedule. -/
theorem exp_smul_axisComponent_eq_distanceSchedule_prod {M : ℕ} (α : PauliAxis)
    (a : SpinVec M ℝ) {C : InteractionTensor M} (hC : IsStrictlyPairwise C)
    (hsym : IsSymmetricCoupling C) (h s : ℝ) :
    NormedSpace.exp (s • axisComponent α a C h) =
      ((List.finRange M).map fun l ↦ rotGate α l (2 * s * a α l)).prod *
        ((List.finRange (distanceScheduleCouplingDepth M)).map fun layer ↦
          distanceScheduleLayerOp α C h s layer).prod := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  let f2d : Fin M → Fin M → QubitMat M := fun j k ↦
    (-Complex.I * (((2 * s * h * C α α j k) / 2 : ℝ) : ℂ)) • (pauliSite M α j * pauliSite M α k)
  have h22_comm : ∀ i l j k : Fin M, Commute (f2d i l) (f2d j k) := fun i l j k ↦
    ((pauliSite_mul_commute_mul α i l j k).smul_left _).smul_right _
  let layerPred (layer : Fin (distanceScheduleCouplingDepth M)) (j k : Fin M) : Bool :=
    if hjk : j < k then decide (distanceScheduleLayer M ⟨(j, k), hjk⟩ = layer) else false
  let layerGen (layer : Fin (distanceScheduleCouplingDepth M)) : QubitMat M :=
    ((List.finRange M).map fun j ↦
      (((List.finRange M).filter (layerPred layer j)).map (f2d j)).sum).sum
  have hlayer_op : ∀ layer : Fin (distanceScheduleCouplingDepth M),
      distanceScheduleLayerOp α C h s layer = NormedSpace.exp (layerGen layer) := fun layer ↦ by
    rw [distanceScheduleLayerOp_def, list_prod_flatMap]
    exact (exp_nested_list_sum_of_commute (List.finRange M)
      (fun j ↦ (List.finRange M).filter (layerPred layer j)) f2d h22_comm).symm
  have hlayer_comm : ∀ l₁ l₂ : Fin (distanceScheduleCouplingDepth M),
      Commute (layerGen l₁) (layerGen l₂) := fun l₁ l₂ ↦ by
    refine commute_list_sum_left fun A hA ↦ commute_list_sum_right fun B hB ↦ ?_
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hA
    obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hB
    refine commute_list_sum_left fun C' hC' ↦ commute_list_sum_right fun D hD ↦ ?_
    obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hC'
    obtain ⟨k₂, _, rfl⟩ := List.mem_map.mp hD
    exact h22_comm j₁ k₁ j₂ k₂
  have hprod_eq :
      ((List.finRange (distanceScheduleCouplingDepth M)).map fun layer ↦
        distanceScheduleLayerOp α C h s layer).prod =
      ((List.finRange M).map fun j ↦
        (((List.finRange M).filter (j < ·)).map fun k ↦
          isingGate α j k (2 * s * h * C α α j k)).prod).prod := by
    simp_rw [hlayer_op, ← exp_list_sum_of_commute _ layerGen fun l₁ _ l₂ _ ↦ hlayer_comm l₁ l₂,
      isingGate_def]
    rw [← exp_nested_list_sum_of_commute (List.finRange M)
      (fun j ↦ (List.finRange M).filter (j < ·)) f2d h22_comm]
    congr 1
    rw [← finset_sum_univ_eq_finRange_sum, ← finset_sum_univ_eq_finRange_sum]
    have hL : (∑ layer : Fin (distanceScheduleCouplingDepth M), layerGen layer) =
        ∑ layer : Fin (distanceScheduleCouplingDepth M),
          ∑ j : Fin M, ∑ k : Fin M, if layerPred layer j k = true then f2d j k else 0 := by
      refine Finset.sum_congr rfl fun layer _ ↦ ?_
      change ((List.finRange M).map fun j ↦
        (((List.finRange M).filter (layerPred layer j)).map (f2d j)).sum).sum = _
      rw [← finset_sum_univ_eq_finRange_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← finset_sum_filter_eq_finRange_filter_sum, Finset.sum_filter]
    have hR : (∑ j : Fin M, (((List.finRange M).filter (j < ·)).map (f2d j)).sum) =
        ∑ j : Fin M, ∑ k : Fin M, if j < k then f2d j k else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← finset_sum_filter_eq_finRange_filter_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hjk : j < k <;> simp [hjk]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j < k
    · simp only [layerPred, hjk, ↓reduceDIte, decide_eq_true_eq, ↓reduceIte]
      rw [Finset.sum_ite_eq Finset.univ (distanceScheduleLayer M ⟨(j, k), hjk⟩)]
      simp
    · simp [layerPred, hjk]
  rw [exp_smul_axisComponent_eq_prod_symm α a hC hsym h s, hprod_eq]

/-! ### 4. Tables 1 and 2: Exact Gate-Count and Circuit-Depth Formulas -/

/-- Single-qubit gate count for one axis component $e^{s\Omega^\alpha}$ on $M$ spins with $c$
coupling terms, where each two-qubit coupling gate uses `g1` single-qubit gates. -/
def componentGate1 (M c g1 : ℕ) : ℕ :=
  M + c * g1

/-- Two-qubit gate count for one axis component $e^{s\Omega^\alpha}$ with $c$ coupling terms,
where each coupling gate uses `g2` two-qubit gates. -/
def componentGate2 (c g2 : ℕ) : ℕ :=
  c * g2

/-- Circuit depth for one fully-connected axis component $e^{s\Omega^\alpha}$ on $M$ spins, where
each parallel coupling layer has depth `d`. Returns `0` when $M = 0$. -/
def componentDepth (M d : ℕ) : ℕ :=
  if M = 0 then 0 else 1 + d * distanceScheduleCouplingDepth M

/-- Single-qubit gate count for $N$ steps of first-order Trotter splitting on $\Omega$ with
$M$ spins and $c$ couplings per axis. -/
def trotterGate1 (N M c g1X g1Z g1Y : ℕ) : ℕ :=
  N * componentGate1 M c g1X + N * componentGate1 M c g1Z + N * componentGate1 M c g1Y

/-- Two-qubit gate count for $N$ steps of first-order Trotter splitting on $\Omega$ with $c$
couplings per axis. -/
def trotterGate2 (N c g2 : ℕ) : ℕ :=
  N * componentGate2 c g2 + N * componentGate2 c g2 + N * componentGate2 c g2

/-- Single-qubit gate count for $N$ steps of second-order Strang splitting on $\Omega$ with
adjacent outer $\Omega^X$ blocks fused across the $N - 1$ inter-step boundaries. -/
def strangGate1 (N M c g1X g1Z g1Y : ℕ) : ℕ :=
  (2 * N - (N - 1)) * componentGate1 M c g1X + (2 * N) * componentGate1 M c g1Z +
    N * componentGate1 M c g1Y

/-- Two-qubit gate count for $N$ steps of second-order Strang splitting on $\Omega$ with
adjacent outer $\Omega^X$ blocks fused across inter-step boundaries. -/
def strangGate2 (N c g2 : ℕ) : ℕ :=
  (2 * N - (N - 1)) * componentGate2 c g2 + (2 * N) * componentGate2 c g2 +
    N * componentGate2 c g2

/-- Single-qubit gate count for $N$ steps of fourth-order Yoshida splitting on $\Omega$ with
$hA = \Omega^X$, $hB = \Omega^Z$, $hC = \Omega^Y$ and outer $\Omega^X$ blocks fused across
inter-step boundaries. -/
def yoshidaGate1 (N M c g1X g1Z g1Y : ℕ) : ℕ :=
  (4 * N - (N - 1)) * componentGate1 M c g1X + (6 * N) * componentGate1 M c g1Z +
    (3 * N) * componentGate1 M c g1Y

/-- Two-qubit gate count for $N$ steps of fourth-order Yoshida splitting on $\Omega$ with
outer $\Omega^X$ blocks fused across inter-step boundaries. -/
def yoshidaGate2 (N c g2 : ℕ) : ℕ :=
  (4 * N - (N - 1)) * componentGate2 c g2 + (6 * N) * componentGate2 c g2 +
    (3 * N) * componentGate2 c g2

/-- Single-qubit gate count for $N$ steps of Modified Yoshida splitting for
$e^{-E} e^W e^E$, fusing outer $e^{\pm \widetilde{E}^Z}$ layers across inter-step boundaries. -/
def modYoshidaGate1 (N M c g1X g1Z g1Y : ℕ) : ℕ :=
  (4 * N) * componentGate1 M c g1X + (6 * N) * componentGate1 M c g1Z +
    (3 * N) * componentGate1 M c g1Y + (2 * N + (2 * N - (N - 1))) * M

/-- Two-qubit gate count for $N$ steps of Modified Yoshida splitting for $e^{-E} e^W e^E$. -/
def modYoshidaGate2 (N c g2 : ℕ) : ℕ :=
  (4 * N) * componentGate2 c g2 + (6 * N) * componentGate2 c g2 +
    (3 * N) * componentGate2 c g2

/-- Circuit depth for $N$ steps of first-order Trotter splitting on fully-connected $M$ spins. -/
def trotterDepth (N M dX dZ dY : ℕ) : ℕ :=
  N * componentDepth M dX + N * componentDepth M dZ + N * componentDepth M dY

/-- Circuit depth for $N$ steps of second-order Strang splitting on fully-connected $M$ spins
with outer $\Omega^X$ fusion across inter-step boundaries. -/
def strangDepth (N M dX dZ dY : ℕ) : ℕ :=
  (2 * N - (N - 1)) * componentDepth M dX + (2 * N) * componentDepth M dZ +
    N * componentDepth M dY

/-- Circuit depth for $N$ steps of fourth-order Yoshida splitting on fully-connected $M$ spins
with outer $\Omega^X$ fusion across inter-step boundaries. -/
def yoshidaDepth (N M dX dZ dY : ℕ) : ℕ :=
  (4 * N - (N - 1)) * componentDepth M dX + (6 * N) * componentDepth M dZ +
    (3 * N) * componentDepth M dY

/-- Circuit depth for $N$ steps of Modified Yoshida splitting on fully-connected $M$ spins with
outer $e^{\pm \widetilde{E}^Z}$ fusion across inter-step boundaries. -/
def modYoshidaDepth (N M dX dZ dY : ℕ) : ℕ :=
  (4 * N) * componentDepth M dX + (6 * N) * componentDepth M dZ +
    (3 * N) * componentDepth M dY + (2 * N + (2 * N - (N - 1)))

/-! #### Native Coupling Gate Counts (`g1X = g1Z = g1Y = 0`, `g2 = 1`) -/

/-- Exact single- and two-qubit gate counts for $N$ steps of first-order Trotter splitting on
$\Omega$ with native coupling gates (`g1X = g1Z = g1Y = 0`, `g2 = 1`). -/
theorem table1_a_i_trotter (N M c : ℕ) :
    trotterGate1 N M c 0 0 0 = 3 * M * N ∧ trotterGate2 N c 1 = 3 * N * c := by
  simp only [trotterGate1, trotterGate2, componentGate1, componentGate2]; constructor <;> ring

/-- Exact single- and two-qubit gate counts for $N \ge 1$ steps of second-order Strang splitting
on $\Omega$ with native coupling gates (`g1X = g1Z = g1Y = 0`, `g2 = 1`). -/
theorem table1_a_i_strang {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    strangGate1 N M c 0 0 0 = 4 * M * N + M ∧ strangGate2 N c 1 = 4 * N * c + c := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [strangGate1, strangGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-- Exact single- and two-qubit gate counts for $N \ge 1$ steps of fourth-order Yoshida splitting
on $\Omega$ with native coupling gates (`g1X = g1Z = g1Y = 0`, `g2 = 1`). -/
theorem table1_a_i_yoshida {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    yoshidaGate1 N M c 0 0 0 = 12 * M * N + M ∧ yoshidaGate2 N c 1 = 12 * N * c + c := by
  have h1 : 4 * N - (N - 1) = 3 * N + 1 := by omega
  simp only [yoshidaGate1, yoshidaGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-- Exact single- and two-qubit gate counts for $N \ge 1$ steps of Modified Yoshida splitting
for $e^{-E} e^W e^E$ with native coupling gates (`g1X = g1Z = g1Y = 0`, `g2 = 1`). -/
theorem table1_b_i_modYoshida {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    modYoshidaGate1 N M c 0 0 0 = 16 * M * N + M ∧ modYoshidaGate2 N c 1 = 13 * c * N := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [modYoshidaGate1, modYoshidaGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-- Native gate-count overhead of Modified Yoshida over standard Yoshida ($N \ge 1$):
$4 M N$ additional single-qubit gates ($3M$ from eliminator layers plus $M$ from unfused
$\Omega^X$) and $c(N - 1)$ additional two-qubit gates. -/
theorem modYoshida_vs_yoshida_native_gates {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    modYoshidaGate1 N M c 0 0 0 = yoshidaGate1 N M c 0 0 0 + 4 * M * N ∧
      modYoshidaGate2 N c 1 + c = yoshidaGate2 N c 1 + c * N := by
  rw [(table1_b_i_modYoshida hN M c).1, (table1_a_i_yoshida hN M c).1,
    (table1_b_i_modYoshida hN M c).2, (table1_a_i_yoshida hN M c).2]
  constructor <;> ring

/-! #### Decomposed Coupling Gate Counts (`g1Y = 3` and Repaired `g1Y = 5`) -/

/-- Exact gate counts for $N$ steps of first-order Trotter splitting on $\Omega$ with decomposed
coupling gates using `g1X = 1`, `g1Z = 1`, `g1Y = 3`, `g2 = 2`. -/
theorem table1_a_ii_trotter_printed (N M c : ℕ) :
    trotterGate1 N M c 1 1 3 = (3 * M + 5 * c) * N ∧ trotterGate2 N c 2 = 6 * c * N := by
  simp only [trotterGate1, trotterGate2, componentGate1, componentGate2]; constructor <;> ring

/-- Exact gate counts for $N \ge 1$ steps of second-order Strang splitting on $\Omega$ with
decomposed coupling gates using `g1X = 1`, `g1Z = 1`, `g1Y = 3`, `g2 = 2`. -/
theorem table1_a_ii_strang_printed {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    strangGate1 N M c 1 1 3 = (4 * M + 6 * c) * N + M + c ∧
      strangGate2 N c 2 = 8 * c * N + 2 * c := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [strangGate1, strangGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-- Exact gate counts for $N \ge 1$ steps of fourth-order Yoshida splitting on $\Omega$ with
decomposed coupling gates using `g1X = 1`, `g1Z = 1`, `g1Y = 3`, `g2 = 2`. -/
theorem table1_a_ii_yoshida_printed {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    yoshidaGate1 N M c 1 1 3 = (12 * M + 18 * c) * N + M + c ∧
      yoshidaGate2 N c 2 = 24 * c * N + 2 * c := by
  have h1 : 4 * N - (N - 1) = 3 * N + 1 := by omega
  simp only [yoshidaGate1, yoshidaGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-- Exact gate counts for $N \ge 1$ steps of Modified Yoshida splitting for $e^{-E} e^W e^E$ with
decomposed coupling gates using `g1X = 1`, `g1Z = 1`, `g1Y = 3`, `g2 = 2`. -/
theorem table1_b_ii_modYoshida_printed {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    modYoshidaGate1 N M c 1 1 3 = (16 * M + 19 * c) * N + M ∧
      modYoshidaGate2 N c 2 = 26 * c * N := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [modYoshidaGate1, modYoshidaGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-- Exact gate counts for $N$ steps of first-order Trotter splitting on $\Omega$ under the
repaired $R_{yy}$ decomposition (`g1X = 1`, `g1Z = 1`, `g1Y = 5`, `g2 = 2`). -/
theorem table1_a_ii_trotter_repaired (N M c : ℕ) :
    trotterGate1 N M c 1 1 5 = (3 * M + 7 * c) * N ∧ trotterGate2 N c 2 = 6 * c * N := by
  simp only [trotterGate1, trotterGate2, componentGate1, componentGate2]; constructor <;> ring

/-- Exact gate counts for $N \ge 1$ steps of second-order Strang splitting on $\Omega$ under the
repaired $R_{yy}$ decomposition (`g1X = 1`, `g1Z = 1`, `g1Y = 5`, `g2 = 2`). -/
theorem table1_a_ii_strang_repaired {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    strangGate1 N M c 1 1 5 = (4 * M + 8 * c) * N + M + c ∧
      strangGate2 N c 2 = 8 * c * N + 2 * c := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [strangGate1, strangGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-- Exact gate counts for $N \ge 1$ steps of fourth-order Yoshida splitting on $\Omega$ under the
repaired $R_{yy}$ decomposition (`g1X = 1`, `g1Z = 1`, `g1Y = 5`, `g2 = 2`). -/
theorem table1_a_ii_yoshida_repaired {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    yoshidaGate1 N M c 1 1 5 = (12 * M + 24 * c) * N + M + c ∧
      yoshidaGate2 N c 2 = 24 * c * N + 2 * c := by
  have h1 : 4 * N - (N - 1) = 3 * N + 1 := by omega
  simp only [yoshidaGate1, yoshidaGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-- Exact gate counts for $N \ge 1$ steps of Modified Yoshida splitting for $e^{-E} e^W e^E$
under the repaired $R_{yy}$ decomposition (`g1X = 1`, `g1Z = 1`, `g1Y = 5`, `g2 = 2`). -/
theorem table1_b_ii_modYoshida_repaired {N : ℕ} (hN : 1 ≤ N) (M c : ℕ) :
    modYoshidaGate1 N M c 1 1 5 = (16 * M + 25 * c) * N + M ∧
      modYoshidaGate2 N c 2 = 26 * c * N := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [modYoshidaGate1, modYoshidaGate2, componentGate1, componentGate2, h1]
  constructor <;> ring

/-! #### Exact Circuit Depths for Odd and Even $M \ge 1$ -/

private lemma componentDepth_odd_rat {M : ℕ} (hM : Odd M) (d : ℕ) :
    (componentDepth M d : ℚ) = 1 + (d : ℚ) * (3 * (M : ℚ) / 2 - 3 / 2) := by
  obtain ⟨k, rfl⟩ := hM
  rw [componentDepth]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, distanceScheduleCouplingDepth_odd]
  push_cast; ring

private lemma componentDepth_even_rat {M : ℕ} (hM : Even M) (hpos : 0 < M) (d : ℕ) :
    (componentDepth M d : ℚ) = 1 + (d : ℚ) * (3 * (M : ℚ) / 2 - 2) := by
  obtain ⟨k, rfl⟩ := hM
  have hk : 1 ≤ k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [h2k, componentDepth]
  simp only [show 2 * k ≠ 0 by omega, ↓reduceIte, distanceScheduleCouplingDepth_even hk]
  have hcast : ((3 * k - 2 : ℕ) : ℚ) = 3 * (k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast [hcast]; ring

/-- Exact circuit depth for $N$ steps of first-order Trotter splitting on $\Omega$ with native
coupling gates (`dX = dZ = dY = 1`) for odd $M$. -/
theorem table2_a_i_trotter_odd (N : ℕ) {M : ℕ} (hM : Odd M) :
    (trotterDepth N M 1 1 1 : ℚ) = (9 * (M : ℚ) / 2 - 3 / 2) * (N : ℚ) := by
  simp only [trotterDepth, Nat.cast_add, Nat.cast_mul, componentDepth_odd_rat hM]; ring

/-- Exact circuit depth for $N$ steps of first-order Trotter splitting on $\Omega$ with native
coupling gates (`dX = dZ = dY = 1`) for even $M \ge 2$. -/
theorem table2_a_i_trotter_even (N : ℕ) {M : ℕ} (hM : Even M) (hpos : 0 < M) :
    (trotterDepth N M 1 1 1 : ℚ) = (9 * (M : ℚ) / 2 - 3) * (N : ℚ) := by
  simp only [trotterDepth, Nat.cast_add, Nat.cast_mul, componentDepth_even_rat hM hpos]; ring

/-- Exact circuit depth for $N \ge 1$ steps of second-order Strang splitting on $\Omega$ with
native coupling gates (`dX = dZ = dY = 1`) for odd $M$. -/
theorem table2_a_i_strang_odd {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Odd M) :
    (strangDepth N M 1 1 1 : ℚ) = (6 * (M : ℚ) - 2) * (N : ℚ) + 3 * (M : ℚ) / 2 - 1 / 2 := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [strangDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_odd_rat hM]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of second-order Strang splitting on $\Omega$ with
native coupling gates (`dX = dZ = dY = 1`) for even $M \ge 2$. -/
theorem table2_a_i_strang_even {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Even M) (hpos : 0 < M) :
    (strangDepth N M 1 1 1 : ℚ) = (6 * (M : ℚ) - 4) * (N : ℚ) + 3 * (M : ℚ) / 2 - 1 := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [strangDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_even_rat hM hpos]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of fourth-order Yoshida splitting on $\Omega$ with
native coupling gates (`dX = dZ = dY = 1`) for odd $M$. -/
theorem table2_a_i_yoshida_odd {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Odd M) :
    (yoshidaDepth N M 1 1 1 : ℚ) =
      (18 * (M : ℚ) - 6) * (N : ℚ) + 3 * (M : ℚ) / 2 - 1 / 2 := by
  have h1 : 4 * N - (N - 1) = 3 * N + 1 := by omega
  simp only [yoshidaDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_odd_rat hM]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of fourth-order Yoshida splitting on $\Omega$ with
native coupling gates (`dX = dZ = dY = 1`) for even $M \ge 2$. -/
theorem table2_a_i_yoshida_even {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Even M) (hpos : 0 < M) :
    (yoshidaDepth N M 1 1 1 : ℚ) =
      (18 * (M : ℚ) - 12) * (N : ℚ) + 3 * (M : ℚ) / 2 - 1 := by
  have h1 : 4 * N - (N - 1) = 3 * N + 1 := by omega
  simp only [yoshidaDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_even_rat hM hpos]
  ring

/-- Exact circuit depth for $N$ steps of first-order Trotter splitting on $\Omega$ with
decomposed coupling gates (`dX = dZ = 3`, `dY = 5`, invariant under the repaired $R_{yy}$
circuit) for odd $M$. -/
theorem table2_a_ii_trotter_odd (N : ℕ) {M : ℕ} (hM : Odd M) :
    (trotterDepth N M 3 3 5 : ℚ) = (33 * (M : ℚ) / 2 - 27 / 2) * (N : ℚ) := by
  simp only [trotterDepth, Nat.cast_add, Nat.cast_mul, componentDepth_odd_rat hM]; ring

/-- Exact circuit depth for $N$ steps of first-order Trotter splitting on $\Omega$ with
decomposed coupling gates (`dX = dZ = 3`, `dY = 5`, invariant under the repaired $R_{yy}$
circuit) for even $M \ge 2$. -/
theorem table2_a_ii_trotter_even (N : ℕ) {M : ℕ} (hM : Even M) (hpos : 0 < M) :
    (trotterDepth N M 3 3 5 : ℚ) = (33 * (M : ℚ) / 2 - 19) * (N : ℚ) := by
  simp only [trotterDepth, Nat.cast_add, Nat.cast_mul, componentDepth_even_rat hM hpos]; ring

/-- Exact circuit depth for $N \ge 1$ steps of second-order Strang splitting on $\Omega$ with
decomposed coupling gates (`dX = dZ = 3`, `dY = 5`, invariant under the repaired $R_{yy}$
circuit) for odd $M$. -/
theorem table2_a_ii_strang_odd {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Odd M) :
    (strangDepth N M 3 3 5 : ℚ) =
      (21 * (M : ℚ) - 17) * (N : ℚ) + 9 * (M : ℚ) / 2 - 7 / 2 := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [strangDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_odd_rat hM]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of second-order Strang splitting on $\Omega$ with
decomposed coupling gates (`dX = dZ = 3`, `dY = 5`, invariant under the repaired $R_{yy}$
circuit) for even $M \ge 2$. -/
theorem table2_a_ii_strang_even {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Even M) (hpos : 0 < M) :
    (strangDepth N M 3 3 5 : ℚ) =
      (21 * (M : ℚ) - 24) * (N : ℚ) + 9 * (M : ℚ) / 2 - 5 := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [strangDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_even_rat hM hpos]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of fourth-order Yoshida splitting on $\Omega$ with
decomposed coupling gates (`dX = dZ = 3`, `dY = 5`, invariant under the repaired $R_{yy}$
circuit) for odd $M$. -/
theorem table2_a_ii_yoshida_odd {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Odd M) :
    (yoshidaDepth N M 3 3 5 : ℚ) =
      (63 * (M : ℚ) - 51) * (N : ℚ) + 9 * (M : ℚ) / 2 - 7 / 2 := by
  have h1 : 4 * N - (N - 1) = 3 * N + 1 := by omega
  simp only [yoshidaDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_odd_rat hM]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of fourth-order Yoshida splitting on $\Omega$ with
decomposed coupling gates (`dX = dZ = 3`, `dY = 5`, invariant under the repaired $R_{yy}$
circuit) for even $M \ge 2$. -/
theorem table2_a_ii_yoshida_even {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Even M) (hpos : 0 < M) :
    (yoshidaDepth N M 3 3 5 : ℚ) =
      (63 * (M : ℚ) - 72) * (N : ℚ) + 9 * (M : ℚ) / 2 - 5 := by
  have h1 : 4 * N - (N - 1) = 3 * N + 1 := by omega
  simp only [yoshidaDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_even_rat hM hpos]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of Modified Yoshida splitting for $e^{-E} e^W e^E$
with native coupling gates (`dX = dZ = dY = 1`) for odd $M$. -/
theorem table2_b_i_modYoshida_odd {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Odd M) :
    (modYoshidaDepth N M 1 1 1 : ℚ) = (39 * (M : ℚ) / 2 - 7 / 2) * (N : ℚ) + 1 := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [modYoshidaDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_odd_rat hM]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of Modified Yoshida splitting for $e^{-E} e^W e^E$
with native coupling gates (`dX = dZ = dY = 1`) for even $M \ge 2$. -/
theorem table2_b_i_modYoshida_even {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Even M) (hpos : 0 < M) :
    (modYoshidaDepth N M 1 1 1 : ℚ) = (39 * (M : ℚ) / 2 - 10) * (N : ℚ) + 1 := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [modYoshidaDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_even_rat hM hpos]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of Modified Yoshida splitting for $e^{-E} e^W e^E$
with decomposed coupling gates (`dX = dZ = 3`, `dY = 5`, invariant under the repaired $R_{yy}$
circuit) for odd $M$. -/
theorem table2_b_ii_modYoshida_odd {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Odd M) :
    (modYoshidaDepth N M 3 3 5 : ℚ) = (135 * (M : ℚ) / 2 - 103 / 2) * (N : ℚ) + 1 := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [modYoshidaDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_odd_rat hM]
  ring

/-- Exact circuit depth for $N \ge 1$ steps of Modified Yoshida splitting for $e^{-E} e^W e^E$
with decomposed coupling gates (`dX = dZ = 3`, `dY = 5`, invariant under the repaired $R_{yy}$
circuit) for even $M \ge 2$. -/
theorem table2_b_ii_modYoshida_even {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : Even M) (hpos : 0 < M) :
    (modYoshidaDepth N M 3 3 5 : ℚ) = (135 * (M : ℚ) / 2 - 74) * (N : ℚ) + 1 := by
  have h1 : 2 * N - (N - 1) = N + 1 := by omega
  simp only [modYoshidaDepth, h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    componentDepth_even_rat hM hpos]
  ring

end Papers.arxiv_2312_08310
