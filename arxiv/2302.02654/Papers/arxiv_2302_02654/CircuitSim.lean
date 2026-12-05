module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02654.Bounds
public import Papers.arxiv_2302_02654.NonGaussian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matchgate + ZZ Circuit Simulation and Gate Equivalences (Sections 3 & 5)

This module formalizes Sections 3 and 5 of *Extending Matchgate Simulation Methods to Universal
Quantum Circuits* (`arXiv:2302.02654`):

* **Pauli transfer matrix multiplicativity** (`pauliTransferMatrix_mul`, `main.tex:294, 497`).
* **`MatchgateZZCircuit` and Section 3 Pauli rank bounds** (`main.tex:488-618`):
  `matchgateZZ_conj_qubitZ_mem_evenSpan`, `pauliRank_matchgateZZ_conj_qubitZ_le`,
  `pauliRank_matchgateZZ_lt_geomBound`, `algorithm1_expectation_eq_sparse_sum`, and
  Subroutine 2 stem invariance (`embedTwoQubitGate_pauliTransfer_eq_zero_of_ne_stem`).
* **Section 5 matchgate-equivalence identities** (`main.tex:369, 769`):
  `matchgateMatrix_rz_rz`, `matchgateMatrix_rz_rz_neg`, `cphaseGate_eq_zz_mul_matchgate`, and
  `not_cphaseGate_eq_naive_zz_rz` (recording the angle/global-phase discrepancy in
  `main.tex:769`).
-/

public section

namespace Papers.arxiv_2302_02654

open scoped Matrix ComplexConjugate Kronecker

/-! ### Section 3: Matchgate + ZZ circuits, Pauli transfer homomorphism & Algorithm 1 -/

/-- Multiplicativity of the Pauli transfer matrix: $R(U V) = R(U) R(V)$
(`main.tex:294, 497`). -/
theorem pauliTransferMatrix_mul (n : ℕ) (U V : QubitMat n) :
    pauliTransferMatrix n (U * V) = pauliTransferMatrix n U * pauliTransferMatrix n V := by
  ext p r
  rw [pauliTransferMatrix_apply, Matrix.mul_apply]
  have hdecomp : Uᴴ * pauliString n p * U =
      ∑ q : Fin n → PauliLabel, pauliTransferMatrix n U p q • pauliString n q := by
    conv_lhs => rw [eq_sum_pauliString n (Uᴴ * pauliString n p * U)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pauliTransferMatrix_apply, Matrix.trace_mul_comm (pauliString n q)]
  have hconj : (U * V)ᴴ * pauliString n p * (U * V) = Vᴴ * (Uᴴ * pauliString n p * U) * V := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hconj, hdecomp, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    pauliTransferMatrix_apply, pauliTransferMatrix_apply]
  ring

/-- A `MatchgateZZCircuit n m` consists of $m + 1$ Gaussian (matchgate) unitaries interleaved
with $m$ parity-preserving $U_{ZZ}(\theta)$ gates, realizing
$U = U_{MG}^{(m)} U_{ZZ}^{(m)} \cdots U_{MG}^{(1)} U_{ZZ}^{(1)} U_{MG}^{(0)}$
(`main.tex:489, 560`). -/
structure MatchgateZZCircuit (n m : ℕ) where
  /-- Real skew-symmetric generator matrix $\alpha_i$ for the $i$-th Gaussian layer. -/
  alpha : Fin (m + 1) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ
  /-- Skew-symmetry condition $\alpha_i^T = -\alpha_i$ for each Gaussian layer. -/
  skew : ∀ i, (alpha i)ᵀ = -(alpha i)
  /-- First qubit index of the $j$-th $U_{ZZ}$ gate ($0 \le j < m$). -/
  qubitA : Fin m → Fin n
  /-- Second qubit index of the $j$-th $U_{ZZ}$ gate ($0 \le j < m$). -/
  qubitB : Fin m → Fin n
  /-- Rotation angle $\theta_j$ of the $j$-th $U_{ZZ}$ gate ($0 \le j < m$). -/
  theta : Fin m → ℝ

/-- Prefix sub-circuit keeping the first $r$ $U_{ZZ}$ gates and $r + 1$ Gaussian layers. -/
def MatchgateZZCircuit.prefix {n m : ℕ} (C : MatchgateZZCircuit n m) (r : ℕ) (hr : r ≤ m) :
    MatchgateZZCircuit n r where
  alpha i := C.alpha ⟨i.val, by omega⟩
  skew i := C.skew ⟨i.val, by omega⟩
  qubitA j := C.qubitA ⟨j.val, by omega⟩
  qubitB j := C.qubitB ⟨j.val, by omega⟩
  theta j := C.theta ⟨j.val, by omega⟩

/-- Total unitary matrix $U = U_{MG}^{(m)} U_{ZZ}^{(m)} \cdots U_{MG}^{(1)} U_{ZZ}^{(1)}
U_{MG}^{(0)}$ of a `MatchgateZZCircuit n m`. -/
noncomputable def MatchgateZZCircuit.unitary {n : ℕ} :
    ∀ {m : ℕ}, MatchgateZZCircuit n m → QubitMat n
  | 0, C => gaussianUnitary n (C.alpha 0)
  | m + 1, C =>
    gaussianUnitary n (C.alpha (Fin.last (m + 1))) *
      zzGate n (C.qubitA (Fin.last m)) (C.qubitB (Fin.last m)) (C.theta (Fin.last m)) *
      (C.prefix m (Nat.le_succ m)).unitary

/-- Unfolding equation for `MatchgateZZCircuit.unitary` at $m = 0$. -/
theorem MatchgateZZCircuit.unitary_zero {n : ℕ} (C : MatchgateZZCircuit n 0) :
    C.unitary = gaussianUnitary n (C.alpha 0) := by
  rfl

/-- Recursive unfolding equation for `MatchgateZZCircuit.unitary` at $m + 1$. -/
theorem MatchgateZZCircuit.unitary_succ {n m : ℕ} (C : MatchgateZZCircuit n (m + 1)) :
    C.unitary =
      gaussianUnitary n (C.alpha (Fin.last (m + 1))) *
        zzGate n (C.qubitA (Fin.last m)) (C.qubitB (Fin.last m)) (C.theta (Fin.last m)) *
        (C.prefix m (Nat.le_succ m)).unitary := by
  rfl

/-- Every `MatchgateZZCircuit` induces a unitary matrix. -/
theorem MatchgateZZCircuit.unitary_mem_unitaryGroup {n : ℕ} :
    ∀ {m : ℕ} (C : MatchgateZZCircuit n m), C.unitary ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ
  | 0, C => gaussianUnitary_mem_unitaryGroup n (C.skew 0)
  | m + 1, C =>
    mul_mem
      (mul_mem
        (gaussianUnitary_mem_unitaryGroup n (C.skew (Fin.last (m + 1))))
        (zzGate_mem_unitaryGroup n _ _ _))
      (C.prefix m (Nat.le_succ m)).unitary_mem_unitaryGroup

/-- **Section 3 subspace containment** (`main.tex:491, 599-606`): for $n \ge 2$, conjugating any
single-qubit observable $Z_j \in \mathcal{L}_n^{(2)}$ by a `MatchgateZZCircuit n m` stays inside
the even-degree Majorana span $\bigsqcup_{r = 1}^{\min(m + 1, n - 1)} \mathcal{L}_n^{(2r)}$. -/
theorem matchgateZZ_conj_qubitZ_mem_evenSpan {n : ℕ} (hn : 2 ≤ n) :
    ∀ {m : ℕ} (C : MatchgateZZCircuit n m) (j : Fin n),
      C.unitaryᴴ * qubitZ n j * C.unitary ∈
        ⨆ r ∈ Finset.Icc 1 (min (m + 1) (n - 1)), majoranaSpan n (2 * r)
  | 0, C, j => by
    rw [MatchgateZZCircuit.unitary_zero]
    have hZ2 : qubitZ n j ∈ majoranaSpan n 2 := by
      rw [qubitZ_eq_majorana n j]
      refine Submodule.smul_mem _ _ ?_
      let S : Finset (Fin (2 * n)) := {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩}
      have hS2 : S.card = 2 := by
        refine Finset.card_pair ?_
        simp [Fin.ext_iff]
      have hprod : majoranaMonomial n S =
          majoranaOp n ⟨2 * j.val, by omega⟩ * majoranaOp n ⟨2 * j.val + 1, by omega⟩ := by
        rw [majoranaMonomial_eq_list_prod]
        let l : List (Fin (2 * n)) := [⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩]
        have hsort : S.sort (· ≤ ·) = l := by
          have hpw : l.Pairwise (· ≤ ·) := by simp [l, -Fin.val_fin_le, Fin.le_def]
          have hnd : l.Nodup := by simp [l, Fin.ext_iff]
          have hperm : List.Perm (S.sort (· ≤ ·)) l :=
            (List.perm_ext_iff_of_nodup (Finset.sort_nodup S (· ≤ ·)) hnd).mpr fun z ↦ by
              rw [Finset.mem_sort]; simp [S, l]
          exact hperm.eq_of_pairwise' (Finset.pairwise_sort S (· ≤ ·)) hpw
        rw [hsort]
        simp [l]
      rw [← hprod]
      exact hS2 ▸ majoranaMonomial_mem_majoranaSpan n S
    have hmem : (gaussianUnitary n (C.alpha 0))ᴴ * qubitZ n j * gaussianUnitary n (C.alpha 0) ∈
        majoranaSpan n 2 :=
      gaussianUnitary_conj_mem_majoranaSpan n 2 (C.skew 0) hZ2
    have h1 : 1 ∈ Finset.Icc 1 (min 1 (n - 1)) := by
      rw [Finset.mem_Icc]
      omega
    exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem h1 hmem)
  | m + 1, C, j => by
    let conjL (U : QubitMat n) : QubitMat n →ₗ[ℂ] QubitMat n :=
      { toFun := fun X ↦ Uᴴ * X * U
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp }
    have hstep_mg : ∀ (K : Finset ℕ) (α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ), αᵀ = -α →
        ∀ {M : QubitMat n}, M ∈ (⨆ r ∈ K, majoranaSpan n (2 * r)) →
          (gaussianUnitary n α)ᴴ * M * gaussianUnitary n α ∈ ⨆ r ∈ K, majoranaSpan n (2 * r) := by
      intro K α hα M hM
      have hle : (⨆ r ∈ K, majoranaSpan n (2 * r)) ≤
          (⨆ r ∈ K, majoranaSpan n (2 * r)).comap (conjL (gaussianUnitary n α)) := by
        refine iSup₂_le fun r hr Y hY ↦ ?_
        exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr
          (gaussianUnitary_conj_mem_majoranaSpan n (2 * r) hα hY))
      exact hle hM
    have hstep_zz : ∀ (R : ℕ) (a b : Fin n) (θ : ℝ) {M : QubitMat n},
        M ∈ (⨆ r ∈ Finset.Icc 1 (min R (n - 1)), majoranaSpan n (2 * r)) →
          (zzGate n a b θ)ᴴ * M * zzGate n a b θ ∈
            ⨆ r ∈ Finset.Icc 1 (min (R + 1) (n - 1)), majoranaSpan n (2 * r) := by
      intro R a b θ M hM
      have hle_all : (⨆ r ∈ Finset.Icc 1 (min R (n - 1)), majoranaSpan n (2 * r)) ≤
          (⨆ r ∈ Finset.Icc 1 (min (R + 1) (n - 1)), majoranaSpan n (2 * r)).comap
            (conjL (zzGate n a b θ)) := by
        refine iSup₂_le fun r hr Y hY ↦ ?_
        change (zzGate n a b θ)ᴴ * Y * zzGate n a b θ ∈
          ⨆ r ∈ Finset.Icc 1 (min (R + 1) (n - 1)), majoranaSpan n (2 * r)
        have hr_bounds := Finset.mem_Icc.mp hr
        by_cases hn2 : n = 2
        · subst hn2
          have hr1 : r = 1 := by omega
          subst hr1
          have hfix : (zzGate 2 a b θ)ᴴ * Y * zzGate 2 a b θ = Y := by
            by_cases hab : a = b
            · subst hab; exact zzGate_conj_of_eq 2 a θ Y
            · rw [majoranaSpan_eq_span] at hY
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
              · rintro _ ⟨S, hS2, rfl⟩
                rw [zzGate_conj_monomial hab θ S]
                have hDuniv : zzMajoranaSupport 2 a b = Finset.univ := by
                  refine Finset.eq_univ_of_card _ ?_
                  rw [card_zzMajoranaSupport hab, Fintype.card_fin]
                have he : Even (zzMajoranaSupport 2 a b ∩ S).card := by
                  rw [hDuniv, Finset.univ_inter, hS2]
                  exact ⟨1, rfl⟩
                simp [he]
              · simp
              · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
              · intro c x _ hx; rw [Matrix.mul_smul, Matrix.smul_mul, hx]
          rw [hfix]
          exact Submodule.mem_iSup_of_mem 1
            (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr (by omega)) hY)
        · by_cases hr1 : r = 1
          · subst hr1
            have hlow := zzGate_conj_mem_low n 2 le_rfl a b θ hY
            have hle : majoranaSpan n 2 ⊔ majoranaSpan n 4 ≤
                ⨆ s ∈ Finset.Icc 1 (min (R + 1) (n - 1)), majoranaSpan n (2 * s) := by
              refine sup_le ?_ ?_
              · exact le_iSup₂_of_le 1 (Finset.mem_Icc.mpr (by omega)) le_rfl
              · exact le_iSup₂_of_le 2 (Finset.mem_Icc.mpr (by omega)) le_rfl
            exact hle hlow
          · by_cases hrtop : r = n - 1
            · have hk_high : 2 * n - 2 ≤ 2 * r := by omega
              have hhigh := zzGate_conj_mem_high n (2 * r) hn hk_high a b θ hY
              have hle : majoranaSpan n (2 * r) ⊔ majoranaSpan n (2 * r - 2) ≤
                  ⨆ s ∈ Finset.Icc 1 (min (R + 1) (n - 1)), majoranaSpan n (2 * s) := by
                refine sup_le ?_ ?_
                · exact le_iSup₂_of_le r (Finset.mem_Icc.mpr (by omega)) le_rfl
                · have hsub : 2 * r - 2 = 2 * (r - 1) := by omega
                  rw [hsub]
                  exact le_iSup₂_of_le (r - 1) (Finset.mem_Icc.mpr (by omega)) le_rfl
              exact hle hhigh
            · have hk_mid : 3 ≤ 2 * r := by omega
              have hmid := zzGate_conj_mem_mid n (2 * r) hk_mid a b θ hY
              have hle : majoranaSpan n (2 * r - 2) ⊔ majoranaSpan n (2 * r) ⊔
                    majoranaSpan n (2 * r + 2) ≤
                  ⨆ s ∈ Finset.Icc 1 (min (R + 1) (n - 1)), majoranaSpan n (2 * s) := by
                refine sup_le (sup_le ?_ ?_) ?_
                · have hsub : 2 * r - 2 = 2 * (r - 1) := by omega
                  rw [hsub]
                  exact le_iSup₂_of_le (r - 1) (Finset.mem_Icc.mpr (by omega)) le_rfl
                · exact le_iSup₂_of_le r (Finset.mem_Icc.mpr (by omega)) le_rfl
                · have hadd : 2 * r + 2 = 2 * (r + 1) := by omega
                  rw [hadd]
                  exact le_iSup₂_of_le (r + 1) (Finset.mem_Icc.mpr (by omega)) le_rfl
              exact hle hmid
      exact hle_all hM
    have hgen : ∀ (k : ℕ) (D : MatchgateZZCircuit n k) (R : ℕ) {M : QubitMat n},
        M ∈ (⨆ r ∈ Finset.Icc 1 (min R (n - 1)), majoranaSpan n (2 * r)) →
          D.unitaryᴴ * M * D.unitary ∈
            ⨆ r ∈ Finset.Icc 1 (min (R + k) (n - 1)), majoranaSpan n (2 * r) := by
      intro k
      induction k with
      | zero =>
        intro D R M hM
        rw [MatchgateZZCircuit.unitary_zero]
        simpa using hstep_mg _ _ (D.skew 0) hM
      | succ k ih =>
        intro D R M hM
        rw [MatchgateZZCircuit.unitary_succ]
        have hre :
            (gaussianUnitary n (D.alpha (Fin.last (k + 1))) *
                zzGate n (D.qubitA (Fin.last k)) (D.qubitB (Fin.last k)) (D.theta (Fin.last k)) *
                (D.prefix k (Nat.le_succ k)).unitary)ᴴ * M *
              (gaussianUnitary n (D.alpha (Fin.last (k + 1))) *
                zzGate n (D.qubitA (Fin.last k)) (D.qubitB (Fin.last k)) (D.theta (Fin.last k)) *
                (D.prefix k (Nat.le_succ k)).unitary) =
            (D.prefix k (Nat.le_succ k)).unitaryᴴ *
              ((zzGate n (D.qubitA (Fin.last k)) (D.qubitB (Fin.last k)) (D.theta (Fin.last k)))ᴴ *
                ((gaussianUnitary n (D.alpha (Fin.last (k + 1))))ᴴ * M *
                  gaussianUnitary n (D.alpha (Fin.last (k + 1)))) *
                zzGate n (D.qubitA (Fin.last k)) (D.qubitB (Fin.last k)) (D.theta (Fin.last k))) *
              (D.prefix k (Nat.le_succ k)).unitary := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        rw [hre]
        have h1 := hstep_mg _ _ (D.skew (Fin.last (k + 1))) hM
        have h2 := hstep_zz R (D.qubitA (Fin.last k)) (D.qubitB (Fin.last k))
          (D.theta (Fin.last k)) h1
        have h3 := ih (D.prefix k (Nat.le_succ k)) (R + 1) h2
        have hadd : R + 1 + k = R + (k + 1) := by omega
        simpa [hadd] using h3
    have hZ2 : qubitZ n j ∈ ⨆ r ∈ Finset.Icc 1 (min 1 (n - 1)), majoranaSpan n (2 * r) := by
      have h1 : 1 ∈ Finset.Icc 1 (min 1 (n - 1)) := Finset.mem_Icc.mpr (by omega)
      refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem h1 ?_)
      rw [qubitZ_eq_majorana n j]
      refine Submodule.smul_mem _ _ ?_
      let S : Finset (Fin (2 * n)) := {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩}
      have hS2 : S.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
      have hprod : majoranaMonomial n S =
          majoranaOp n ⟨2 * j.val, by omega⟩ * majoranaOp n ⟨2 * j.val + 1, by omega⟩ := by
        rw [majoranaMonomial_eq_list_prod]
        let l : List (Fin (2 * n)) := [⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩]
        have hsort : S.sort (· ≤ ·) = l := by
          have hpw : l.Pairwise (· ≤ ·) := by simp [l, -Fin.val_fin_le, Fin.le_def]
          have hnd : l.Nodup := by simp [l, Fin.ext_iff]
          have hperm : List.Perm (S.sort (· ≤ ·)) l :=
            (List.perm_ext_iff_of_nodup (Finset.sort_nodup S (· ≤ ·)) hnd).mpr fun z ↦ by
              rw [Finset.mem_sort]; simp [S, l]
          exact hperm.eq_of_pairwise' (Finset.pairwise_sort S (· ≤ ·)) hpw
        rw [hsort]; simp [l]
      rw [← hprod]
      have hmemS := majoranaMonomial_mem_majoranaSpan n S
      rw [hS2] at hmemS
      simpa using hmemS
    simpa [Nat.add_comm] using hgen (m + 1) C 1 hZ2

/-- **Section 3 Pauli rank bound** (`main.tex:598-606`): for $n \ge 2$, the Heisenberg-evolved
observable $U^\dagger Z_j U$ of any `MatchgateZZCircuit n m` has Pauli rank bounded by
$\sum_{r = 1}^{\min(m + 1, n - 1)} \binom{2n}{2r}$. -/
theorem pauliRank_matchgateZZ_conj_qubitZ_le {n m : ℕ} (hn : 2 ≤ n)
    (C : MatchgateZZCircuit n m) (j : Fin n) :
    pauliRank n (C.unitaryᴴ * qubitZ n j * C.unitary) ≤
      ∑ r ∈ Finset.Icc 1 (min (m + 1) (n - 1)), (2 * n).choose (2 * r) := by
  have hmem := matchgateZZ_conj_qubitZ_mem_evenSpan hn C j
  let K : Finset ℕ := (Finset.Icc 1 (min (m + 1) (n - 1))).image (2 * ·)
  have hmemK : C.unitaryᴴ * qubitZ n j * C.unitary ∈ ⨆ k ∈ K, majoranaSpan n k := by
    have hle : (⨆ r ∈ Finset.Icc 1 (min (m + 1) (n - 1)), majoranaSpan n (2 * r)) ≤
        ⨆ k ∈ K, majoranaSpan n k := by
      refine iSup₂_le fun r hr ↦ ?_
      exact le_iSup₂_of_le (2 * r) (Finset.mem_image_of_mem _ hr) le_rfl
    exact hle hmem
  have hrank := pauliRank_le_sum_choose_of_mem_biSup n K hmemK
  have hsum : ∑ k ∈ K, (2 * n).choose k =
      ∑ r ∈ Finset.Icc 1 (min (m + 1) (n - 1)), (2 * n).choose (2 * r) := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    dsimp only at hxy
    omega
  exact hsum ▸ hrank

/-- End-to-end polynomial-regime Pauli rank bound combining Section 3 (`MatchgateZZCircuit`) with
Lemma 6 (`fullEvenBinomSum_lt`, `main.tex:604, 653, 686`): for $m \le m_c(n)$ ($n \ge 4$),
$$\chi(U^\dagger Z_j U) < \binom{2n}{2m + 2} \frac{1}{1 - r(n, m)}.$$ -/
theorem pauliRank_matchgateZZ_lt_geomBound {n m : ℕ} (hn : 4 ≤ n) (hm : m ≤ criticalM n)
    (C : MatchgateZZCircuit n m) (j : Fin n) :
    (pauliRank n (C.unitaryᴴ * qubitZ n j * C.unitary) : ℝ) <
      ((2 * n).choose (2 * m + 2) : ℝ) / (1 - geomRatio n m) := by
  have hm' : m + 1 ≤ n / 2 := by
    rw [criticalM_eq_div_sub_one] at hm
    omega
  have hmin : min (m + 1) (n - 1) = m + 1 := by omega
  have hrank := pauliRank_matchgateZZ_conj_qubitZ_le (by omega) C j
  rw [hmin] at hrank
  have hcast : (pauliRank n (C.unitaryᴴ * qubitZ n j * C.unitary) : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 (m + 1), ((2 * n).choose (2 * r) : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hrank
    simpa [Nat.cast_sum] using h
  exact lt_of_le_of_lt hcast (fullEvenBinomSum_lt hm')

/-- **Algorithm 1 sparse inner-product correctness** (`main.tex:560-581`): evaluating
$\mathrm{Tr}(U^\dagger M U \rho)$ by summing $\mathrm{Tr}(\rho P) v_P$ over only the
$\chi(U^\dagger M U)$ nonzero Pauli-basis entries $P \in \mathrm{supp}(U^\dagger M U)$ yields
the exact expectation value. -/
theorem algorithm1_expectation_eq_sparse_sum (n : ℕ) (U M ρ : QubitMat n) :
    (Uᴴ * M * U * ρ).trace =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → PauliLabel ↦
          pauliObsVec n (Uᴴ * M * U) p ≠ 0),
        pauliObsVec n (Uᴴ * M * U) p * (ρ * pauliString n p).trace := by
  have h1 : (Uᴴ * M * U * ρ).trace =
      ∑ p : Fin n → PauliLabel,
        pauliObsVec n (Uᴴ * M * U) p * (ρ * pauliString n p).trace := by
    conv_lhs => rw [eq_sum_pauliString n (Uᴴ * M * U)]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauliObsVec_apply,
      Matrix.trace_mul_comm (pauliString n p) ρ]
  rw [h1, ← Finset.sum_filter_of_ne (p := fun p ↦ pauliObsVec n (Uᴴ * M * U) p ≠ 0)]
  intro p _ hp
  exact fun h0 ↦ hp (by rw [h0, zero_mul])

/-- Two-qubit gate $G$ embedded on qubits $q_0, q_1 \in \mathrm{Fin}\,n$ (Subroutines 1–3,
`main.tex:501-553`). -/
def embedTwoQubitGate {n : ℕ} (q₀ q₁ : Fin n) (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    QubitMat n :=
  Matrix.of fun x y ↦
    if ∀ k : Fin n, k ≠ q₀ → k ≠ q₁ → x k = y k then
      G (x q₀, x q₁) (y q₀, y q₁)
    else 0

private theorem pauliI_eq_one : pauliI = (1 : Matrix Bool Bool ℂ) := by
  ext x y
  have h := congr_fun (congr_fun (pauliString_const_I 1) (fun _ ↦ x)) (fun _ ↦ y)
  simpa [Matrix.one_apply, funext_iff] using h

private theorem embedTwoQubitGate_conjTranspose {n : ℕ} (q₀ q₁ : Fin n)
    (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (embedTwoQubitGate q₀ q₁ G)ᴴ = embedTwoQubitGate q₀ q₁ Gᴴ := by
  ext x y
  simp only [embedTwoQubitGate, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ∀ k : Fin n, k ≠ q₀ → k ≠ q₁ → x k = y k
  · have h' : ∀ k : Fin n, k ≠ q₀ → k ≠ q₁ → y k = x k := fun k h0 h1 ↦ (h k h0 h1).symm
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h').elim, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
  · have h' : ¬ ∀ k : Fin n, k ≠ q₀ → k ≠ q₁ → y k = x k := fun hc ↦
      h fun k h0 h1 ↦ (hc k h0 h1).symm
    rw [ite_eq_right_iff.mpr fun hc ↦ (h' hc).elim, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      star_zero]

private theorem embedTwoQubitGate_comm_singleQubit {n : ℕ} (q₀ q₁ k : Fin n)
    (hk0 : k ≠ q₀) (hk1 : k ≠ q₁) (w : PauliLabel)
    (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    embedTwoQubitGate q₀ q₁ G * pauliString n (fun i ↦ if i = k then w else .I) =
      pauliString n (fun i ↦ if i = k then w else .I) * embedTwoQubitGate q₀ q₁ G := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hdiag_L : ∀ z : Fin n → Bool,
      pauliString n (fun i ↦ if i = k then w else .I) z y =
        if ∀ i ≠ k, z i = y i then singlePauli w (z k) (y k) else 0 := by
    intro z
    rw [pauliString_apply]
    by_cases hall : ∀ i ≠ k, z i = y i
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hall).elim, Finset.prod_eq_single k]
      · simp
      · intro i _ hik
        simp [hik, pauliI_eq_one, hall i hik]
      · simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hall hc).elim]
      push Not at hall
      rcases hall with ⟨i, hik, hzy⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hik, pauliI_eq_one, hzy]
  have hdiag_R : ∀ z : Fin n → Bool,
      pauliString n (fun i ↦ if i = k then w else .I) x z =
        if ∀ i ≠ k, x i = z i then singlePauli w (x k) (z k) else 0 := by
    intro z
    rw [pauliString_apply]
    by_cases hall : ∀ i ≠ k, x i = z i
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hall).elim, Finset.prod_eq_single k]
      · simp
      · intro i _ hik
        simp [hik, pauliI_eq_one, hall i hik]
      · simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hall hc).elim]
      push Not at hall
      rcases hall with ⟨i, hik, hxz⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hik, pauliI_eq_one, hxz]
  simp_rw [hdiag_L, hdiag_R]
  have hsumL :
      ∑ z : Fin n → Bool,
        embedTwoQubitGate q₀ q₁ G x z *
          (if ∀ i ≠ k, z i = y i then singlePauli w (z k) (y k) else 0) =
      ∑ b : Bool,
        embedTwoQubitGate q₀ q₁ G x (Function.update y k b) * singlePauli w b (y k) := by
    rw [← Finset.sum_filter_of_ne (p := fun z : Fin n → Bool ↦ ∀ i ≠ k, z i = y i)
      (fun z _ hne ↦ by by_contra h; exact hne (by simp [h]))]
    refine Finset.sum_bij (fun z _ ↦ z k) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ hzk
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      ext i
      by_cases hik : i = k
      · subst hik; exact hzk
      · rw [h1 i hik, h2 i hik]
    · intro b _
      refine ⟨Function.update y k b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hik; simp [hik]
    · intro z hz
      have h1 := (Finset.mem_filter.mp hz).2
      have hupd : Function.update y k (z k) = z := by
        ext i; by_cases hik : i = k
        · subst hik; simp
        · simp [hik, h1 i hik]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim, hupd]
  have hsumR :
      ∑ z : Fin n → Bool,
        (if ∀ i ≠ k, x i = z i then singlePauli w (x k) (z k) else 0) *
          embedTwoQubitGate q₀ q₁ G z y =
      ∑ b : Bool,
        singlePauli w (x k) b * embedTwoQubitGate q₀ q₁ G (Function.update x k b) y := by
    rw [← Finset.sum_filter_of_ne (p := fun z : Fin n → Bool ↦ ∀ i ≠ k, x i = z i)
      (fun z _ hne ↦ by by_contra h; exact hne (by simp [h]))]
    refine Finset.sum_bij (fun z _ ↦ z k) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ hzk
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      ext i
      by_cases hik : i = k
      · subst hik; exact hzk
      · rw [← h1 i hik, ← h2 i hik]
    · intro b _
      refine ⟨Function.update x k b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hik; simp [hik]
    · intro z hz
      have h1 := (Finset.mem_filter.mp hz).2
      have hupd : Function.update x k (z k) = z := by
        ext i; by_cases hik : i = k
        · subst hik; simp
        · simp [hik, ← h1 i hik]
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim, hupd]
  rw [hsumL, hsumR]
  by_cases hother : ∀ i : Fin n, i ≠ q₀ → i ≠ q₁ → i ≠ k → x i = y i
  · have hL_val : ∀ b : Bool,
        embedTwoQubitGate q₀ q₁ G x (Function.update y k b) =
          if x k = b then G (x q₀, x q₁) (y q₀, y q₁) else 0 := by
      intro b
      simp only [embedTwoQubitGate, Matrix.of_apply, Function.update_of_ne hk0.symm,
        Function.update_of_ne hk1.symm]
      by_cases hxb : x k = b
      · rw [ite_eq_left_iff.mpr, ite_eq_left_iff.mpr]
        · intro hc; exact (hc hxb).elim
        · intro hc; exfalso; apply hc
          intro i hi0 hi1
          by_cases hik : i = k
          · subst hik; simpa using hxb
          · rw [Function.update_of_ne hik]; exact hother i hi0 hi1 hik
      · rw [ite_eq_right_iff.mpr, ite_eq_right_iff.mpr]
        · intro hc; exact (hxb hc).elim
        · intro hc; exact (hxb (by simpa using hc k hk0 hk1)).elim
    have hR_val : ∀ b : Bool,
        embedTwoQubitGate q₀ q₁ G (Function.update x k b) y =
          if b = y k then G (x q₀, x q₁) (y q₀, y q₁) else 0 := by
      intro b
      simp only [embedTwoQubitGate, Matrix.of_apply, Function.update_of_ne hk0.symm,
        Function.update_of_ne hk1.symm]
      by_cases hby : b = y k
      · rw [ite_eq_left_iff.mpr, ite_eq_left_iff.mpr]
        · intro hc; exact (hc hby).elim
        · intro hc; exfalso; apply hc
          intro i hi0 hi1
          by_cases hik : i = k
          · subst hik; simpa using hby
          · rw [Function.update_of_ne hik]; exact hother i hi0 hi1 hik
      · rw [ite_eq_right_iff.mpr, ite_eq_right_iff.mpr]
        · intro hc; exact (hby hc).elim
        · intro hc; exact (hby (by simpa using hc k hk0 hk1)).elim
    simp_rw [hL_val, hR_val]
    simp [mul_comm]
  · push Not at hother
    rcases hother with ⟨i, hi0, hi1, hik, hxy⟩
    have hL0 : ∀ b : Bool, embedTwoQubitGate q₀ q₁ G x (Function.update y k b) = 0 := by
      intro b
      simp only [embedTwoQubitGate, Matrix.of_apply]
      refine ite_eq_right_iff.mpr fun hc ↦ ?_
      exact (hxy (by simpa [Function.update_of_ne hik] using hc i hi0 hi1)).elim
    have hR0 : ∀ b : Bool, embedTwoQubitGate q₀ q₁ G (Function.update x k b) y = 0 := by
      intro b
      simp only [embedTwoQubitGate, Matrix.of_apply]
      refine ite_eq_right_iff.mpr fun hc ↦ ?_
      exact (hxy (by simpa [Function.update_of_ne hik] using hc i hi0 hi1)).elim
    simp [hL0, hR0]

/-- **Subroutine 2 stem-invariance theorem** (`main.tex:525-553`): conjugating any $n$-qubit Pauli
string $P$ by a two-qubit gate supported on qubits $(q_0, q_1)$ produces a linear combination of
Pauli strings with the exact same stem outside $\{q_0, q_1\}$ — all Pauli transfer entries between
strings with differing stems vanish identically. -/
theorem embedTwoQubitGate_pauliTransfer_eq_zero_of_ne_stem {n : ℕ} (q₀ q₁ : Fin n)
    (G : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    {p r : Fin n → PauliLabel} {k : Fin n} (hk0 : k ≠ q₀) (hk1 : k ≠ q₁) (hpr : p k ≠ r k) :
    pauliTransferMatrix n (embedTwoQubitGate q₀ q₁ G) p r = 0 := by
  rw [pauliTransferMatrix_apply]
  suffices htr :
      ((embedTwoQubitGate q₀ q₁ G)ᴴ * pauliString n p * embedTwoQubitGate q₀ q₁ G *
        pauliString n r).trace = 0 by
    rw [htr, mul_zero]
  have hex : ∃ (w : PauliLabel) (s₁ s₂ : ℂ), s₁ * s₂ = -1 ∧
      singlePauli w * singlePauli (p k) * singlePauli w = s₁ • singlePauli (p k) ∧
      singlePauli w * singlePauli (r k) * singlePauli w = s₂ • singlePauli (r k) := by
    have hmul : ∀ a b : PauliLabel,
        singlePauli a * singlePauli b * singlePauli a =
          (if a = .I ∨ b = .I ∨ a = b then (1 : ℂ) else -1) • singlePauli b := by
      intro a b
      rw [singlePauli_mul_eq, Matrix.smul_mul, singlePauli_mul_eq, smul_smul]
      cases a <;> cases b <;> simp
    cases hpk : p k <;> cases hrk : r k
    · exact (hpr (by rw [hpk, hrk])).elim
    · exact ⟨.Z, 1, -1, by norm_num, by simpa using hmul .Z .I, by simpa using hmul .Z .X⟩
    · exact ⟨.Z, 1, -1, by norm_num, by simpa using hmul .Z .I, by simpa using hmul .Z .Y⟩
    · exact ⟨.X, 1, -1, by norm_num, by simpa using hmul .X .I, by simpa using hmul .X .Z⟩
    · exact ⟨.Z, -1, 1, by norm_num, by simpa using hmul .Z .X, by simpa using hmul .Z .I⟩
    · exact (hpr (by rw [hpk, hrk])).elim
    · exact ⟨.X, 1, -1, by norm_num, by simpa using hmul .X .X, by simpa using hmul .X .Y⟩
    · exact ⟨.X, 1, -1, by norm_num, by simpa using hmul .X .X, by simpa using hmul .X .Z⟩
    · exact ⟨.Z, -1, 1, by norm_num, by simpa using hmul .Z .Y, by simpa using hmul .Z .I⟩
    · exact ⟨.Y, 1, -1, by norm_num, by simpa using hmul .Y .Y, by simpa using hmul .Y .X⟩
    · exact (hpr (by rw [hpk, hrk])).elim
    · exact ⟨.Y, 1, -1, by norm_num, by simpa using hmul .Y .Y, by simpa using hmul .Y .Z⟩
    · exact ⟨.X, -1, 1, by norm_num, by simpa using hmul .X .Z, by simpa using hmul .X .I⟩
    · exact ⟨.Z, 1, -1, by norm_num, by simpa using hmul .Z .Z, by simpa using hmul .Z .X⟩
    · exact ⟨.Z, 1, -1, by norm_num, by simpa using hmul .Z .Z, by simpa using hmul .Z .Y⟩
    · exact (hpr (by rw [hpk, hrk])).elim
  obtain ⟨w, s₁, s₂, hs12, hwp, hwr⟩ := hex
  let W : QubitMat n := pauliString n (fun i ↦ if i = k then w else .I)
  have hWW : W * W = 1 := pauliString_mul_self n _
  have hWG : embedTwoQubitGate q₀ q₁ G * W = W * embedTwoQubitGate q₀ q₁ G :=
    embedTwoQubitGate_comm_singleQubit q₀ q₁ k hk0 hk1 w G
  have hWGh : (embedTwoQubitGate q₀ q₁ G)ᴴ * W = W * (embedTwoQubitGate q₀ q₁ G)ᴴ := by
    rw [embedTwoQubitGate_conjTranspose]
    exact embedTwoQubitGate_comm_singleQubit q₀ q₁ k hk0 hk1 w Gᴴ
  have hWconj : ∀ (f : Fin n → PauliLabel) (s : ℂ),
      singlePauli w * singlePauli (f k) * singlePauli w = s • singlePauli (f k) →
        W * pauliString n f * W = s • pauliString n f := by
    intro f s hsf
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hW_entry : ∀ a b : Fin n → Bool,
        W a b = if ∀ i ≠ k, a i = b i then singlePauli w (a k) (b k) else 0 := by
      intro a b
      dsimp only [W]
      rw [pauliString_apply]
      by_cases hall : ∀ i ≠ k, a i = b i
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hall).elim, Finset.prod_eq_single k]
        · simp
        · intro i _ hik; simp [hik, pauliI_eq_one, hall i hik]
        · simp
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hall hc).elim]
        push Not at hall
        rcases hall with ⟨i, hik, hab⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hik, pauliI_eq_one, hab]
    have hinner : ∀ z : Fin n → Bool,
        (W * pauliString n f) x z =
          ∑ b₁ : Bool, singlePauli w (x k) b₁ *
            pauliString n f (Function.update x k b₁) z := by
      intro z
      rw [Matrix.mul_apply]
      simp_rw [hW_entry]
      rw [← Finset.sum_filter_of_ne (p := fun u : Fin n → Bool ↦ ∀ i ≠ k, x i = u i)
        (fun u _ hne ↦ by by_contra h; exact hne (by simp [h]))]
      refine Finset.sum_bij (fun u _ ↦ u k) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ huk
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        ext i; by_cases hik : i = k
        · subst hik; exact huk
        · rw [← h1 i hik, ← h2 i hik]
      · intro b₁ _
        refine ⟨Function.update x k b₁, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hik; simp [hik]
      · intro u hu
        have h1 := (Finset.mem_filter.mp hu).2
        have hupd : Function.update x k (u k) = u := by
          ext i; by_cases hik : i = k
          · subst hik; simp
          · simp [hik, ← h1 i hik]
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim, hupd]
    have houter :
        ∑ z : Fin n → Bool, (W * pauliString n f) x z * W z y =
          ∑ b₂ : Bool, (W * pauliString n f) x (Function.update y k b₂) *
            singlePauli w b₂ (y k) := by
      simp_rw [hW_entry]
      rw [← Finset.sum_filter_of_ne (p := fun z : Fin n → Bool ↦ ∀ i ≠ k, z i = y i)
        (fun z _ hne ↦ by by_contra h; exact hne (by simp [h]))]
      refine Finset.sum_bij (fun z _ ↦ z k) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro z₁ hz₁ z₂ hz₂ hzk
        have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        ext i; by_cases hik : i = k
        · subst hik; exact hzk
        · rw [h1 i hik, h2 i hik]
      · intro b₂ _
        refine ⟨Function.update y k b₂, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hik; simp [hik]
      · intro z hz
        have h1 := (Finset.mem_filter.mp hz).2
        have hupd : Function.update y k (z k) = z := by
          ext i; by_cases hik : i = k
          · subst hik; simp
          · simp [hik, h1 i hik]
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc h1).elim, hupd]
    rw [houter]
    simp_rw [hinner]
    have hpf : ∀ b₁ b₂ : Bool,
        pauliString n f (Function.update x k b₁) (Function.update y k b₂) =
          singlePauli (f k) b₁ b₂ *
            ∏ i ∈ Finset.univ.erase k, singlePauli (f i) (x i) (y i) := by
      intro b₁ b₂
      rw [pauliString_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [hik]
    simp_rw [hpf]
    have hstep :
        ∑ b₂ : Bool,
          (∑ b₁ : Bool, singlePauli w (x k) b₁ *
            (singlePauli (f k) b₁ b₂ *
              ∏ i ∈ Finset.univ.erase k, singlePauli (f i) (x i) (y i))) *
            singlePauli w b₂ (y k) =
        ((singlePauli w * singlePauli (f k) * singlePauli w) (x k) (y k)) *
          ∏ i ∈ Finset.univ.erase k, singlePauli (f i) (x i) (y i) := by
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
      ring
    rw [hstep, hsf, Matrix.smul_apply, smul_eq_mul, pauliString_apply,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_assoc]
  set M := (embedTwoQubitGate q₀ q₁ G)ᴴ * pauliString n p * embedTwoQubitGate q₀ q₁ G *
    pauliString n r
  have hWMW : W * M * W = -M := by
    calc
      W * M * W
        = (W * (embedTwoQubitGate q₀ q₁ G)ᴴ) * pauliString n p *
            (embedTwoQubitGate q₀ q₁ G * (pauliString n r * W)) := by
          simp only [M, Matrix.mul_assoc]
      _ = (embedTwoQubitGate q₀ q₁ G)ᴴ * W * pauliString n p * (W * W) *
            embedTwoQubitGate q₀ q₁ G * pauliString n r * W := by
          rw [← hWGh, hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (embedTwoQubitGate q₀ q₁ G)ᴴ * (W * pauliString n p * W) *
            (W * embedTwoQubitGate q₀ q₁ G) * pauliString n r * W := by
          simp only [Matrix.mul_assoc]
      _ = (embedTwoQubitGate q₀ q₁ G)ᴴ * (W * pauliString n p * W) *
            embedTwoQubitGate q₀ q₁ G * (W * pauliString n r * W) := by
          rw [← hWG]; simp only [Matrix.mul_assoc]
      _ = (embedTwoQubitGate q₀ q₁ G)ᴴ * (s₁ • pauliString n p) *
            embedTwoQubitGate q₀ q₁ G * (s₂ • pauliString n r) := by
          rw [hWconj p s₁ hwp, hWconj r s₂ hwr]
      _ = (s₁ * s₂) • M := by
          simp only [M, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
      _ = -M := by rw [hs12, neg_smul, one_smul]
  have htr_neg : M.trace = -M.trace := by
    calc
      M.trace = (W * W * M).trace := by rw [hWW, Matrix.one_mul]
      _ = (W * (W * M)).trace := by rw [Matrix.mul_assoc]
      _ = (W * M * W).trace := by rw [Matrix.trace_mul_comm W (W * M)]
      _ = (-M).trace := by rw [hWMW]
      _ = -M.trace := Matrix.trace_neg M
  have h2 : (2 : ℂ) * M.trace = 0 := by
    calc
      (2 : ℂ) * M.trace = M.trace + M.trace := by ring
      _ = M.trace + (-M.trace) := by conv_lhs => arg 2; rw [htr_neg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Section 5: Matchgate-equivalence identities (`main.tex:369, 769`) -/

/-- Single-qubit $Z$-rotation on the first qubit is a matchgate:
$G(R_z(\theta), R_z(\theta)) = R_z(\theta) \otimes I$ (`main.tex:369, 769`). -/
theorem matchgateMatrix_rz_rz (θ : ℝ) :
    matchgateMatrix (rzGate θ) (rzGate θ) = rzGate θ ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [matchgateMatrix_apply, rzGate_apply, Matrix.kroneckerMap_apply]

/-- Single-qubit $Z$-rotation on the second qubit is a matchgate:
$G(R_z(\theta), R_z(-\theta)) = I \otimes R_z(\theta)$ (`main.tex:769`). -/
theorem matchgateMatrix_rz_rz_neg (θ : ℝ) :
    matchgateMatrix (rzGate θ) (rzGate (-θ)) = (1 : Matrix Bool Bool ℂ) ⊗ₖ rzGate θ := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [matchgateMatrix_apply, rzGate_apply, Matrix.kroneckerMap_apply, neg_div]

/-- **Section 5 CPhase matchgate equivalence** (`main.tex:769`): up to the global phase
$e^{i\varphi / 4}$, every controlled-phase gate $\mathrm{CPhase}(\varphi)$ decomposes as a
$U_{ZZ}(\varphi / 4)$ rotation times the matchgate $G(R_z(\varphi), I)$:
$$\mathrm{CPhase}(\varphi) = e^{i \varphi / 4} e^{i (\varphi / 4) Z \otimes Z} G(R_z(\varphi), I).$$
Note that $\det(R_z(\varphi)) = 1 = \det(I)$, so $G(R_z(\varphi), I)$ is a genuine matchgate. -/
theorem cphaseGate_eq_zz_mul_matchgate (φ : ℝ) :
    cphaseGate φ =
      Complex.exp (Complex.I * ((φ / 4 : ℝ) : ℂ)) •
        (NormedSpace.exp ((Complex.I * ((φ / 4 : ℝ) : ℂ)) • (pauliZ ⊗ₖ pauliZ)) *
          matchgateMatrix (rzGate φ) (1 : Matrix Bool Bool ℂ)) := by
  have hZZ2 : (pauliZ ⊗ₖ pauliZ) * (pauliZ ⊗ₖ pauliZ) = 1 := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
      simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [exp_I_smul_involution_eq_cos_add_sin hZZ2 (φ / 4)]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  have hpos : ((Real.cos (φ / 4) : ℝ) : ℂ) + Complex.I * ((Real.sin (φ / 4) : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((φ / 4 : ℝ) : ℂ)) := by
    rw [mul_comm Complex.I ((φ / 4 : ℝ) : ℂ), Complex.exp_mul_I]
    simp [mul_comm]
  have hneg : ((Real.cos (φ / 4) : ℝ) : ℂ) - Complex.I * ((Real.sin (φ / 4) : ℝ) : ℂ) =
      Complex.exp (-(Complex.I * ((φ / 4 : ℝ) : ℂ))) := by
    rw [show -(Complex.I * ((φ / 4 : ℝ) : ℂ)) = ((-(φ / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp [sub_eq_add_neg, mul_comm]
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp only [cphaseGate_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.add_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
      matchgateMatrix_apply, rzGate_apply, pauliZ_apply, smul_eq_mul,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg,
      neg_neg, neg_zero]
  · rw [hpos, ← Complex.exp_add, ← Complex.exp_add]
    have hexp : Complex.I * ((φ / 4 : ℝ) : ℂ) +
        (Complex.I * ((φ / 4 : ℝ) : ℂ) + -(Complex.I * ((φ : ℂ) / 2))) = 0 := by
      push_cast; ring
    rw [hexp, Complex.exp_zero]
  · rw [← sub_eq_add_neg, hneg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · rw [← sub_eq_add_neg, hneg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · rw [hpos, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring

/-- Counterexample witness for `main.tex:769`: the literal formula $e^{i\theta Z \otimes Z}
G(R_z(2\theta), I)$ at $\theta = \pi / 2$ has diagonal $(1, -i, -i, -1)$ and is therefore not
equal (even up to a global phase) to $\mathrm{CPhase}(\pi / 2) = \mathrm{diag}(1, 1, 1, i)$. -/
theorem not_cphaseGate_eq_naive_zz_rz :
    ¬ ∃ c : ℂ, cphaseGate (Real.pi / 2) =
      c • (NormedSpace.exp ((Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • (pauliZ ⊗ₖ pauliZ)) *
        matchgateMatrix (rzGate (2 * (Real.pi / 2))) (1 : Matrix Bool Bool ℂ)) := by
  have hZZ2 : (pauliZ ⊗ₖ pauliZ) * (pauliZ ⊗ₖ pauliZ) = 1 := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
      simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rintro ⟨c, hc⟩
  rw [exp_I_smul_involution_eq_cos_add_sin hZZ2 (Real.pi / 2)] at hc
  have h00 := congr_fun (congr_fun hc (false, false)) (false, false)
  have h01 := congr_fun (congr_fun hc (false, true)) (false, true)
  simp only [cphaseGate_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, Matrix.add_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
    matchgateMatrix_apply, rzGate_apply, pauliZ_apply, smul_eq_mul,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    ↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_self,
    false_and, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg, neg_mul] at h00 h01
  have hexp : Complex.exp (-(Complex.I * ((2 * (Real.pi / 2) : ℝ) / 2 : ℂ))) = -Complex.I := by
    have harg : -(Complex.I * ((2 * (Real.pi / 2) : ℝ) / 2 : ℂ)) =
        -(Real.pi / 2 * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp] at h00
  have hc1 : c = 1 := by
    have hmul : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hmul, mul_one] at h00
    exact h00.symm
  rw [hc1, one_mul] at h01
  have hI : Complex.I = -1 := by
    have := congr_arg (· * (-1)) h01
    simpa using this.symm
  have hI_im := congr_arg Complex.im hI
  simp at hI_im

end Papers.arxiv_2302_02654
