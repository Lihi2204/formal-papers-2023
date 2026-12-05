/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.Architectures
public import TauCeti.Analysis.Matrix.Cayley
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Admittance Matrix Synthesis and Cayley Scattering Transform for BD-RIS

This module formalizes Section II and the inverse Cayley recovery
relation from Section IV of Nerini, Shen, Li, and Clerckx (`arXiv:2305.05013v2`):

* Admittance matrices $\mathbf{Y} \in \mathbb{C}^{N \times N}$ synthesized from shunt admittances
  $Y_n$ and symmetric inter-port admittances $Y_{n,m}$, inverse recovery, and support on the
  architecture graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$.
* General admittance scattering $\boldsymbol{\Theta}(\mathbf{Y}) =
  (\mathbf{I} + Z_0 \mathbf{Y})^{-1}(\mathbf{I} - Z_0 \mathbf{Y})$ and lossless purely susceptive
  Cayley scattering $\boldsymbol{\Theta}(\mathbf{B}) =
  (\mathbf{I} + j Z_0 \mathbf{B})^{-1}(\mathbf{I} - j Z_0 \mathbf{B})$.
* Invertibility of $\mathbf{I} \pm j Z_0 \mathbf{B}$, unitarity and complex symmetry of
  $\boldsymbol{\Theta}$, diagonal specialization, the linear Cayley relation
  $\boldsymbol{\Theta} u = w \iff \mathbf{B}(j Z_0 (u + w)) = u - w$, block-diagonal decoupling
  across partitions and connected components, and inverse Cayley susceptance recovery.

## Main declarations

* `Papers.arxiv_2305_05013.admittanceOfComponents` and
  `Papers.arxiv_2305_05013.architectureGraph`: admittance synthesis/recovery and architecture
  graph $\mathcal{G}$.
* `Papers.arxiv_2305_05013.admittanceScattering`: general admittance scattering matrix
  $(\mathbf{I} + Z_0 \mathbf{Y})^{-1}(\mathbf{I} - Z_0 \mathbf{Y})$.
* `Papers.arxiv_2305_05013.cayleyScattering`: lossless susceptance scattering matrix
  $(\mathbf{I} + j Z_0 \mathbf{B})^{-1}(\mathbf{I} - j Z_0 \mathbf{B})$.
* `Papers.arxiv_2305_05013.invCayleySusceptance`,
  `Papers.arxiv_2305_05013.cayleyScattering_invCayleySusceptance`, and
  `Papers.arxiv_2305_05013.invCayleySusceptance_cayleyScattering`: inverse Cayley recovery of
  real symmetric $\mathbf{B}$ from complex symmetric unitary $\boldsymbol{\Theta}$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2305.05013v2`, Section II):

* `\eqref{eq:T(Y)}`: `admittanceScattering`, `admittanceScattering_isSymm`,
  `admittanceScattering_diagonal`, `admittanceScattering_I_smul`,
  `admittanceScattering_eq_zero_of_partition_ne`.
* `\eqref{eq:T(B)}`: `cayleyScattering`, `cayleyScattering_eq_tauCeti_cayley`,
  `cayleyScattering_diagonal`, `cayleyScattering_diagonal_exp`,
  `cayleyScattering_mem_unitaryGroup`, `cayleyScattering_isSymm`,
  `cayleyScattering_mulVec_eq_iff`, `cayleyScattering_eq_zero_of_partition_ne`,
  `cayleyScattering_eq_zero_of_connectedComponentMk_ne`.
* `\eqref{eq:Yij}`: `admittanceOfComponents`, `admittanceOfComponents_isSymm`,
  `interPortAdmittance_admittanceOfComponents`, `shuntAdmittance_admittanceOfComponents`,
  `admittanceOfComponents_recover`, `architectureGraph`,
  `architectureGraph_interPortAdmittance_adj`, `admittanceOfComponents_isGraphSupported`.
* Inverse Cayley recovery (`\eqref{eq:optimal fully}`--`\eqref{eq:system1}`):
  `isUnit_one_add_cayleyScattering`, `invCayleySusceptance`, `invCayleySusceptance_isSymm`,
  `cayleyScattering_invCayleySusceptance`, `invCayleySusceptance_cayleyScattering`.
-/

public section

namespace Papers.arxiv_2305_05013

open Complex Matrix SimpleGraph

/-- Standard reference impedance $Z_0 = 50\,\Omega$ used in microwave scattering parameters. -/
@[expose] def z0Standard : ℝ := 50

/-- Unfolding lemma for `z0Standard`. -/
theorem z0Standard_def : z0Standard = 50 := rfl

section Admittance

variable {N : ℕ}

/-- Admittance matrix $\mathbf{Y} \in \mathbb{C}^{N \times N}$ constructed from shunt admittances
$Y_n$ to ground and inter-port admittances $Y_{n,m}$ via
$[\mathbf{Y}]_{n,m} = -Y_{n,m}$ for $n \ne m$ and
$[\mathbf{Y}]_{n,n} = Y_n + \sum_{k \ne n} Y_{n,k}$. -/
def admittanceOfComponents (shunt : Fin N → ℂ) (inter : Fin N → Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦
    if n = m then
      shunt n + ∑ k ∈ Finset.univ.erase n, inter n k
    else
      -inter n m

/-- Unfolding lemma for `admittanceOfComponents`. -/
theorem admittanceOfComponents_def (shunt : Fin N → ℂ) (inter : Fin N → Fin N → ℂ) :
    admittanceOfComponents shunt inter =
      Matrix.of fun n m ↦
        if n = m then
          shunt n + ∑ k ∈ Finset.univ.erase n, inter n k
        else
          -inter n m := by
  unfold admittanceOfComponents; rfl

/-- Off-diagonal entry formula for `admittanceOfComponents`. -/
@[simp]
theorem admittanceOfComponents_apply_ne (shunt : Fin N → ℂ) (inter : Fin N → Fin N → ℂ)
    {n m : Fin N} (hnm : n ≠ m) :
    admittanceOfComponents shunt inter n m = -inter n m := by
  simp [admittanceOfComponents, hnm]

/-- Diagonal entry formula for `admittanceOfComponents`. -/
@[simp]
theorem admittanceOfComponents_apply_self (shunt : Fin N → ℂ) (inter : Fin N → Fin N → ℂ)
    (n : Fin N) :
    admittanceOfComponents shunt inter n n =
      shunt n + ∑ k ∈ Finset.univ.erase n, inter n k := by
  simp [admittanceOfComponents]

/-- Reciprocity: if inter-port admittances are symmetric ($Y_{n,m} = Y_{m,n}$), the resulting
admittance matrix satisfies $\mathbf{Y}^T = \mathbf{Y}$. -/
theorem admittanceOfComponents_isSymm (shunt : Fin N → ℂ) {inter : Fin N → Fin N → ℂ}
    (hsymm : ∀ n m, inter n m = inter m n) :
    (admittanceOfComponents shunt inter).IsSymm := by
  ext n m
  by_cases hnm : n = m
  · subst hnm; rfl
  · simp [hnm, Ne.symm hnm, hsymm m n]

/-- Inter-port admittance recovered from an admittance matrix via $Y_{n,m} = -[\mathbf{Y}]_{n,m}$
for $n \ne m$ (and $0$ on the diagonal). -/
def interPortAdmittance (Y : Matrix (Fin N) (Fin N) ℂ) (n m : Fin N) : ℂ :=
  if n = m then 0 else -Y n m

/-- Unfolding lemma for `interPortAdmittance`. -/
theorem interPortAdmittance_def (Y : Matrix (Fin N) (Fin N) ℂ) (n m : Fin N) :
    interPortAdmittance Y n m = if n = m then 0 else -Y n m := by
  unfold interPortAdmittance; rfl

/-- Shunt admittance to ground recovered from an admittance matrix via
$Y_n = \sum_k [\mathbf{Y}]_{n,k}$. -/
def shuntAdmittance (Y : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) : ℂ :=
  ∑ k : Fin N, Y n k

/-- Unfolding lemma for `shuntAdmittance`. -/
theorem shuntAdmittance_def (Y : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    shuntAdmittance Y n = ∑ k : Fin N, Y n k := by
  unfold shuntAdmittance; rfl

/-- Symmetry of recovered inter-port admittances when $\mathbf{Y}^T = \mathbf{Y}$. -/
theorem interPortAdmittance_isSymm {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Y.IsSymm)
    (n m : Fin N) :
    interPortAdmittance Y n m = interPortAdmittance Y m n := by
  by_cases hnm : n = m
  · subst hnm; rfl
  · simp [interPortAdmittance, hnm, Ne.symm hnm, hY.apply m n]

/-- Recovering off-diagonal inter-port admittances from `admittanceOfComponents`. -/
@[simp]
theorem interPortAdmittance_admittanceOfComponents (shunt : Fin N → ℂ)
    (inter : Fin N → Fin N → ℂ) {n m : Fin N} (hnm : n ≠ m) :
    interPortAdmittance (admittanceOfComponents shunt inter) n m = inter n m := by
  simp [interPortAdmittance, hnm]

/-- Recovering shunt admittances from `admittanceOfComponents`. -/
@[simp]
theorem shuntAdmittance_admittanceOfComponents (shunt : Fin N → ℂ)
    (inter : Fin N → Fin N → ℂ) (n : Fin N) :
    shuntAdmittance (admittanceOfComponents shunt inter) n = shunt n := by
  rw [shuntAdmittance, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
    admittanceOfComponents_apply_self]
  have hsum :
      ∑ k ∈ Finset.univ.erase n, admittanceOfComponents shunt inter n k =
        -∑ k ∈ Finset.univ.erase n, inter n k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnk : n ≠ k := (Finset.ne_of_mem_erase hk).symm
    simp [hnk]
  rw [hsum]
  ring

/-- Synthesizing an arbitrary symmetric admittance matrix $\mathbf{Y}$ from its recovered shunt
and inter-port admittances. -/
theorem admittanceOfComponents_recover (Y : Matrix (Fin N) (Fin N) ℂ) :
    admittanceOfComponents (shuntAdmittance Y) (interPortAdmittance Y) = Y := by
  ext n m
  by_cases hnm : n = m
  · subst hnm
    rw [admittanceOfComponents_apply_self, shuntAdmittance,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    have hsum :
        ∑ k ∈ Finset.univ.erase n, interPortAdmittance Y n k =
          -∑ k ∈ Finset.univ.erase n, Y n k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnk : n ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp [interPortAdmittance, hnk]
    rw [hsum]
    ring
  · simp [hnm, interPortAdmittance]

/-- The simple undirected graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ of a symmetric
inter-port admittance network, with an edge between distinct ports $n$ and $m$ iff
$Y_{n,m} \ne 0$. -/
def architectureGraph (inter : Fin N → Fin N → ℂ)
    (hsymm : ∀ n m, inter n m = inter m n) : SimpleGraph (Fin N) where
  Adj n m := n ≠ m ∧ inter n m ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hsymm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `architectureGraph`. -/
@[simp]
theorem architectureGraph_adj (inter : Fin N → Fin N → ℂ)
    (hsymm : ∀ n m, inter n m = inter m n) (n m : Fin N) :
    (architectureGraph inter hsymm).Adj n m ↔ n ≠ m ∧ inter n m ≠ 0 :=
  Iff.rfl

/-- Adjacency characterization of `architectureGraph` built from `interPortAdmittance Y`. -/
theorem architectureGraph_interPortAdmittance_adj {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y.IsSymm) (n m : Fin N) :
    (architectureGraph (interPortAdmittance Y) (interPortAdmittance_isSymm hY)).Adj n m ↔
      n ≠ m ∧ Y n m ≠ 0 := by
  rw [architectureGraph_adj]
  by_cases hnm : n = m
  · simp [hnm]
  · simp [interPortAdmittance, hnm]

/-- An admittance matrix synthesized from symmetric inter-port admittances is supported on its
`architectureGraph`. -/
theorem admittanceOfComponents_isGraphSupported (shunt : Fin N → ℂ)
    {inter : Fin N → Fin N → ℂ} (hsymm : ∀ n m, inter n m = inter m n) :
    (admittanceOfComponents shunt inter).IsGraphSupported (architectureGraph inter hsymm) := by
  intro n m hnm hadj
  rw [architectureGraph_adj] at hadj
  have hinter : inter n m = 0 := by
    by_contra hne
    exact hadj ⟨hnm, hne⟩
  simp [hnm, hinter]

end Admittance

section Cayley

/-- Realification of a real matrix into $\mathbb{C}^{V \times V}$. -/
@[expose] noncomputable def ofRealMatrix {V : Type*} (B : Matrix V V ℝ) :
    Matrix V V ℂ :=
  B.map Complex.ofReal

/-- Entry evaluation for `ofRealMatrix`. -/
@[simp]
theorem ofRealMatrix_apply {V : Type*} (B : Matrix V V ℝ) (i j : V) :
    ofRealMatrix B i j = (B i j : ℂ) :=
  rfl

/-- `ofRealMatrix` preserves transpose. -/
theorem ofRealMatrix_transpose {V : Type*} (B : Matrix V V ℝ) :
    (ofRealMatrix B)ᵀ = ofRealMatrix Bᵀ :=
  rfl

/-- A real symmetric matrix lifts to a Hermitian complex matrix. -/
theorem ofRealMatrix_isHermitian {V : Type*} {B : Matrix V V ℝ} (hB : B.IsSymm) :
    (ofRealMatrix B).IsHermitian := by
  ext i j
  simp [hB.apply j i]

private lemma ofRealMatrix_neg_smul_isHermitian {V : Type*} (Z0 : ℝ) {B : Matrix V V ℝ}
    (hB : B.IsSymm) :
    ((-Z0 : ℂ) • ofRealMatrix B).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hB.apply j i]

private lemma one_sub_I_smul_neg_eq {V : Type*} [DecidableEq V] (Z0 : ℝ) (B : Matrix V V ℝ) :
    (1 : Matrix V V ℂ) - Complex.I • ((-Z0 : ℂ) • ofRealMatrix B) =
      1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B := by
  ext i j
  simp [sub_eq_add_neg, mul_assoc]

private lemma one_add_I_smul_neg_eq {V : Type*} [DecidableEq V] (Z0 : ℝ) (B : Matrix V V ℝ) :
    (1 : Matrix V V ℂ) + Complex.I • ((-Z0 : ℂ) • ofRealMatrix B) =
      1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B := by
  ext i j
  simp [sub_eq_add_neg, mul_assoc]

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma commute_one_add_one_sub (A : Matrix V V ℂ) :
    Commute (1 + A) (1 - A) := by
  unfold Commute SemiconjBy
  simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg]
  abel_nf

private lemma nonsing_inv_mul_comm_of_commute {P M : Matrix V V ℂ} (hPM : Commute P M)
    (hu : IsUnit P.det) :
    P⁻¹ * M = M * P⁻¹ := by
  calc
    P⁻¹ * M = P⁻¹ * (M * (P * P⁻¹)) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = P⁻¹ * ((M * P) * P⁻¹) := by rw [Matrix.mul_assoc M]
    _ = (P⁻¹ * P) * (M * P⁻¹) := by rw [← hPM.eq]; simp only [Matrix.mul_assoc]
    _ = M * P⁻¹ := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

private lemma nonsing_inv_mul_eq_zero_of_partition_ne {P M : Matrix V V ℂ}
    (hu : IsUnit P.det) {ι : Type*} (π : V → ι)
    (hP : ∀ a b : V, π a ≠ π b → P a b = 0) (hM : ∀ a b : V, π a ≠ π b → M a b = 0)
    {i j : V} (hij : π i ≠ π j) :
    (P⁻¹ * M) i j = 0 := by
  classical
  have hinj : Function.Injective P.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det P).mpr hu)
  have hPinv : ∀ a b : V, π a ≠ π b → P⁻¹ a b = 0 := by
    intro a b hab
    let v : V → ℂ := fun r ↦ P⁻¹ r b
    let w : V → ℂ := fun r ↦ if π r = π b then v r else 0
    have hPv : P *ᵥ v = Pi.single b 1 := by
      ext r
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv P hu) r) b
      simp only [Matrix.mulVec, dotProduct, v, Pi.single_apply, eq_comm]
      simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using hmul.symm
    have hPw : P *ᵥ w = Pi.single b 1 := by
      ext r
      by_cases hrb : π r = π b
      · have hrow : (P *ᵥ w) r = (P *ᵥ v) r := by
          simp only [Matrix.mulVec, dotProduct, w]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hcb : π c = π b
          · simp [hcb]
          · have hrc : π r ≠ π c := fun h ↦ hcb (h.symm.trans hrb)
            simp [hcb, hP r c hrc]
        rw [hrow, hPv]
      · have hne_rb : r ≠ b := fun h ↦ hrb (congrArg π h)
        rw [Pi.single_eq_of_ne hne_rb]
        simp only [Matrix.mulVec, dotProduct, w]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hcb : π c = π b
        · have hrc : π r ≠ π c := fun h ↦ hrb (h.trans hcb)
          simp [hcb, hP r c hrc]
        · simp [hcb]
    have hwv : w = v := hinj (hPw.trans hPv.symm)
    have hwa := congrFun hwv a
    simp [w, v, hab] at hwa
    exact hwa.symm
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hic : π i = π c
  · have hcj : π c ≠ π j := fun hcj ↦ hij (hic.trans hcj)
    rw [hM c j hcj, mul_zero]
  · rw [hPinv i c hic, zero_mul]

/-- General admittance scattering transform $\boldsymbol{\Theta}(\mathbf{Y}) =
(\mathbf{I} + Z_0 \mathbf{Y})^{-1}(\mathbf{I} - Z_0 \mathbf{Y})$ (\eqref{eq:T(Y)}). -/
@[expose] noncomputable def admittanceScattering (Z0 : ℝ) (Y : Matrix V V ℂ) : Matrix V V ℂ :=
  (1 + (Z0 : ℂ) • Y)⁻¹ * (1 - (Z0 : ℂ) • Y)

/-- Unfolding lemma for `admittanceScattering`. -/
theorem admittanceScattering_def (Z0 : ℝ) (Y : Matrix V V ℂ) :
    admittanceScattering Z0 Y = (1 + (Z0 : ℂ) • Y)⁻¹ * (1 - (Z0 : ℂ) • Y) :=
  rfl

/-- Complex symmetry $\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$ of `admittanceScattering`
for reciprocal networks ($\mathbf{Y}^T = \mathbf{Y}$) with invertible
$\mathbf{I} + Z_0 \mathbf{Y}$. -/
theorem admittanceScattering_isSymm (Z0 : ℝ) {Y : Matrix V V ℂ} (hY : Y.IsSymm)
    (hu : IsUnit (1 + (Z0 : ℂ) • Y).det) :
    (admittanceScattering Z0 Y).IsSymm := by
  have hcomm : (1 + (Z0 : ℂ) • Y)⁻¹ * (1 - (Z0 : ℂ) • Y) =
      (1 - (Z0 : ℂ) • Y) * (1 + (Z0 : ℂ) • Y)⁻¹ :=
    nonsing_inv_mul_comm_of_commute (commute_one_add_one_sub ((Z0 : ℂ) • Y)) hu
  rw [IsSymm, admittanceScattering_def, hcomm, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_smul, hY.eq]
  exact hcomm

/-- Block-diagonal invariance of `admittanceScattering` along any index partition
$\pi : V \to \iota$ when $\mathbf{Y}$ vanishes across distinct fibers of $\pi$. -/
theorem admittanceScattering_eq_zero_of_partition_ne (Z0 : ℝ) {Y : Matrix V V ℂ}
    (hu : IsUnit (1 + (Z0 : ℂ) • Y).det) {ι : Type*} (π : V → ι)
    (hblock : ∀ i j : V, π i ≠ π j → Y i j = 0) {i j : V} (hij : π i ≠ π j) :
    admittanceScattering Z0 Y i j = 0 := by
  rw [admittanceScattering_def]
  refine nonsing_inv_mul_eq_zero_of_partition_ne hu π ?_ ?_ hij
  · intro a b hab
    have hne : a ≠ b := fun h ↦ hab (congrArg π h)
    simp [hne, hblock a b hab]
  · intro a b hab
    have hne : a ≠ b := fun h ↦ hab (congrArg π h)
    simp [hne, hblock a b hab]

/-- Diagonal specialization of `admittanceScattering` (`main.tex:274`):
$[\boldsymbol{\Theta}(\mathrm{diag}(Y))]_{i,i} = (1 - Z_0 Y_i) / (1 + Z_0 Y_i)$. -/
theorem admittanceScattering_diagonal (Z0 : ℝ) {Y : V → ℂ}
    (hY : ∀ i, 1 + (Z0 : ℂ) * Y i ≠ 0) :
    admittanceScattering Z0 (Matrix.diagonal Y) =
      Matrix.diagonal (fun i ↦ (1 - (Z0 : ℂ) * Y i) / (1 + (Z0 : ℂ) * Y i)) := by
  set P := 1 + (Z0 : ℂ) • Matrix.diagonal Y
  set D := Matrix.diagonal (fun i ↦ (1 - (Z0 : ℂ) * Y i) / (1 + (Z0 : ℂ) * Y i))
  have hPdiag : P = Matrix.diagonal (fun i ↦ 1 + (Z0 : ℂ) * Y i) := by
    ext i j
    by_cases hij : i = j <;> simp [P, hij]
  have hu : IsUnit P.det := by
    rw [hPdiag, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hY i)
  have hPD : P * admittanceScattering Z0 (Matrix.diagonal Y) = P * D := by
    have hL : P * admittanceScattering Z0 (Matrix.diagonal Y) =
        1 - (Z0 : ℂ) • Matrix.diagonal Y := by
      rw [admittanceScattering_def, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [hL]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [P, D, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, Matrix.sub_apply,
        mul_div_cancel₀ _ (hY i)]
    · simp [P, D, Matrix.mul_diagonal, hij]
  calc
    admittanceScattering Z0 (Matrix.diagonal Y) =
        (P⁻¹ * P) * admittanceScattering Z0 (Matrix.diagonal Y) := by
      rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = P⁻¹ * (P * admittanceScattering Z0 (Matrix.diagonal Y)) := by rw [Matrix.mul_assoc]
    _ = P⁻¹ * (P * D) := by rw [hPD]
    _ = (P⁻¹ * P) * D := by rw [← Matrix.mul_assoc]
    _ = D := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Invertibility of $\mathbf{I} + j Z_0 \mathbf{B}$ for real symmetric $\mathbf{B}$. -/
theorem isUnit_one_add_I_smul (Z0 : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    IsUnit (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B) := by
  rw [← one_sub_I_smul_neg_eq, Matrix.isUnit_iff_isUnit_det]
  exact (ofRealMatrix_neg_smul_isHermitian Z0 hB).isUnit_det_one_sub_I_smul

/-- Invertibility of $\mathbf{I} - j Z_0 \mathbf{B}$ for real symmetric $\mathbf{B}$. -/
theorem isUnit_one_sub_I_smul (Z0 : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    IsUnit (1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B) := by
  rw [← one_add_I_smul_neg_eq, Matrix.isUnit_iff_isUnit_det]
  exact
    (ofRealMatrix_neg_smul_isHermitian Z0 hB).isUnit_det_one_add_I_smul

private lemma isUnit_det_one_add_I_smul (Z0 : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    IsUnit (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_I_smul Z0 hB)

/-- Scattering matrix $\boldsymbol{\Theta} = (\mathbf{I} + j Z_0 \mathbf{B})^{-1}
(\mathbf{I} - j Z_0 \mathbf{B})$ of a lossless purely susceptive BD-RIS network
(\eqref{eq:T(B)}). -/
@[expose] noncomputable def cayleyScattering (Z0 : ℝ) (B : Matrix V V ℝ) :
    Matrix V V ℂ :=
  (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B)⁻¹ *
    (1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B)

/-- Unfolding lemma for `cayleyScattering`. -/
theorem cayleyScattering_def (Z0 : ℝ) (B : Matrix V V ℝ) :
    cayleyScattering Z0 B =
      (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B)⁻¹ *
        (1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B) :=
  rfl

/-- Purely susceptive specialization $\boldsymbol{\Theta}(j\mathbf{B}) =
\boldsymbol{\Theta}(\mathbf{B})$ connecting \eqref{eq:T(Y)} and \eqref{eq:T(B)}. -/
@[simp]
theorem admittanceScattering_I_smul (Z0 : ℝ) (B : Matrix V V ℝ) :
    admittanceScattering Z0 (Complex.I • ofRealMatrix B) = cayleyScattering Z0 B := by
  rw [admittanceScattering_def, cayleyScattering_def]
  simp only [smul_smul, mul_comm (Z0 : ℂ) Complex.I]

/-- Bridge between `cayleyScattering` and `Matrix.cayley` from `TauCeti`. -/
theorem cayleyScattering_eq_tauCeti_cayley (Z0 : ℝ) (B : Matrix V V ℝ) :
    cayleyScattering Z0 B = Matrix.cayley ((-Z0 : ℂ) • ofRealMatrix B) := by
  rw [Matrix.cayley_eq_inv_mul, cayleyScattering_def,
    one_sub_I_smul_neg_eq, one_add_I_smul_neg_eq]

/-- Left multiplication by $\mathbf{I} + j Z_0 \mathbf{B}$ cancels the inverse in
`cayleyScattering`. -/
theorem one_add_I_smul_mul_cayleyScattering (Z0 : ℝ) {B : Matrix V V ℝ}
    (hB : B.IsSymm) :
    (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B) * cayleyScattering Z0 B =
      1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B := by
  rw [cayleyScattering_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_one_add_I_smul Z0 hB), Matrix.one_mul]

/-- The factors $(\mathbf{I} + j Z_0 \mathbf{B})^{-1}$ and $\mathbf{I} - j Z_0 \mathbf{B}$
commute. -/
theorem cayleyScattering_eq_mul_inv (Z0 : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    cayleyScattering Z0 B =
      (1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B) *
        (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B)⁻¹ :=
  nonsing_inv_mul_comm_of_commute
    (commute_one_add_one_sub ((Complex.I * (Z0 : ℂ)) • ofRealMatrix B))
    (isUnit_det_one_add_I_smul Z0 hB)

/-- Complex symmetry $\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$ of `cayleyScattering` for
real symmetric $\mathbf{B}$. -/
theorem cayleyScattering_isSymm (Z0 : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    (cayleyScattering Z0 B).IsSymm := by
  have hsymm_ofReal : (ofRealMatrix B)ᵀ = ofRealMatrix B := by
    rw [ofRealMatrix_transpose, hB.eq]
  rw [IsSymm, cayleyScattering_eq_mul_inv Z0 hB, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_smul, hsymm_ofReal]
  exact cayleyScattering_eq_mul_inv Z0 hB

/-- Unitarity $\boldsymbol{\Theta} \in U(V)$ ($\boldsymbol{\Theta}^H \boldsymbol{\Theta} =
\boldsymbol{\Theta}\boldsymbol{\Theta}^H = \mathbf{I}$) of `cayleyScattering` for real
symmetric $\mathbf{B}$. -/
theorem cayleyScattering_mem_unitaryGroup (Z0 : ℝ) {B : Matrix V V ℝ}
    (hB : B.IsSymm) :
    cayleyScattering Z0 B ∈ Matrix.unitaryGroup V ℂ := by
  rw [cayleyScattering_eq_tauCeti_cayley]
  exact (ofRealMatrix_neg_smul_isHermitian Z0 hB).cayley_mem_unitaryGroup

/-- Diagonal specialization of `cayleyScattering` for single-connected (diagonal) RIS:
$[\boldsymbol{\Theta}]_{i,i} = (1 - j Z_0 d_i) / (1 + j Z_0 d_i)$. -/
theorem cayleyScattering_diagonal (Z0 : ℝ) (d : V → ℝ) :
    cayleyScattering Z0 (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦
        (1 - Complex.I * (Z0 : ℂ) * (d i : ℂ)) / (1 + Complex.I * (Z0 : ℂ) * (d i : ℂ))) := by
  set P := 1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (Matrix.diagonal d)
  set D := Matrix.diagonal (fun i ↦
    (1 - Complex.I * (Z0 : ℂ) * (d i : ℂ)) / (1 + Complex.I * (Z0 : ℂ) * (d i : ℂ)))
  have hu : IsUnit P.det := isUnit_det_one_add_I_smul Z0 (Matrix.isSymm_diagonal d)
  have hPD : P * cayleyScattering Z0 (Matrix.diagonal d) = P * D := by
    rw [one_add_I_smul_mul_cayleyScattering Z0 (Matrix.isSymm_diagonal d)]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : 1 + Complex.I * (Z0 : ℂ) * (d i : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      simp only [P, D, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, ofRealMatrix_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
        Matrix.sub_apply, mul_div_cancel₀ _ hne]
    · simp [P, D, Matrix.mul_diagonal, hij]
  calc
    cayleyScattering Z0 (Matrix.diagonal d) =
        (P⁻¹ * P) * cayleyScattering Z0 (Matrix.diagonal d) := by
      rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = P⁻¹ * (P * cayleyScattering Z0 (Matrix.diagonal d)) := by rw [Matrix.mul_assoc]
    _ = P⁻¹ * (P * D) := by rw [hPD]
    _ = (P⁻¹ * P) * D := by rw [← Matrix.mul_assoc]
    _ = D := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Phase-shift exponential form of `cayleyScattering` for diagonal (single-connected) RIS
(`main.tex:277`): $[\boldsymbol{\Theta}]_{i,i} = e^{j \theta_i}$ with
$\theta_i = -2 \arctan(Z_0 d_i)$. -/
theorem cayleyScattering_diagonal_exp (Z0 : ℝ) (d : V → ℝ) :
    cayleyScattering Z0 (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦
        Complex.exp ((↑(-2 * Real.arctan (Z0 * d i)) : ℂ) * Complex.I)) := by
  rw [cayleyScattering_eq_tauCeti_cayley]
  have hdiag :
      (-Z0 : ℂ) • ofRealMatrix (Matrix.diagonal d) =
        Matrix.diagonal (fun i ↦ ((-(Z0 * d i) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, ofRealMatrix_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    · simp [hij]
  rw [hdiag, Matrix.cayley_diagonal_ofReal]
  congr 1
  funext i
  rw [Real.arctan_neg, mul_neg, ← neg_mul]

/-- Linearization of the Cayley scattering equation (\eqref{eq:optimal fully}--\eqref{eq:system1}):
for real symmetric $\mathbf{B}$ and vectors $u, w \in \mathbb{C}^V$,
$\boldsymbol{\Theta}(Z_0, \mathbf{B}) u = w$ if and only if
$\mathbf{B}(j Z_0 (u + w)) = u - w$. -/
theorem cayleyScattering_mulVec_eq_iff (Z0 : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm)
    (u w : V → ℂ) :
    cayleyScattering Z0 B *ᵥ u = w ↔
      ofRealMatrix B *ᵥ ((Complex.I * (Z0 : ℂ)) • (u + w)) = u - w := by
  have hu := isUnit_det_one_add_I_smul Z0 hB
  constructor
  · intro h
    have h1 := congrArg (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B).mulVec h
    rw [Matrix.mulVec_mulVec, one_add_I_smul_mul_cayleyScattering Z0 hB,
      add_mulVec, one_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec] at h1
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, smul_add]
    linear_combination -h1
  · intro h
    have h1 :
        (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B) *ᵥ w =
          (1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B) *ᵥ u := by
      rw [add_mulVec, one_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, smul_add] at h
      linear_combination h
    have h2 := congrArg (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B)⁻¹.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at h2
    exact h2.symm

/-- Zero susceptance produces the identity scattering matrix $\boldsymbol{\Theta} = \mathbf{I}$. -/
@[simp]
theorem cayleyScattering_zero (Z0 : ℝ) :
    cayleyScattering Z0 (0 : Matrix V V ℝ) = 1 := by
  have h0 : ofRealMatrix (0 : Matrix V V ℝ) = 0 := by ext; simp
  rw [cayleyScattering_def]
  simp [h0]

/-- Block-diagonal invariance of the Cayley scattering matrix along any index partition
$\pi : V \to \iota$ when $\mathbf{B}$ vanishes across distinct fibers of $\pi$. -/
theorem cayleyScattering_eq_zero_of_partition_ne (Z0 : ℝ) {B : Matrix V V ℝ}
    (hB : B.IsSymm) {ι : Type*} (π : V → ι)
    (hblock : ∀ i j : V, π i ≠ π j → B i j = 0) {i j : V} (hij : π i ≠ π j) :
    cayleyScattering Z0 B i j = 0 := by
  rw [← admittanceScattering_I_smul]
  have hu : IsUnit (1 + (Z0 : ℂ) • (Complex.I • ofRealMatrix B)).det := by
    convert isUnit_det_one_add_I_smul Z0 hB using 2
    simp only [smul_smul, mul_comm (Z0 : ℂ) Complex.I]
  exact admittanceScattering_eq_zero_of_partition_ne Z0 hu π
    (fun a b hab ↦ by simp [hblock a b hab]) hij

/-- If $\mathbf{B}$ is supported on a simple graph $G$, then its Cayley scattering matrix
$\boldsymbol{\Theta}(Z_0, \mathbf{B})$ vanishes between distinct connected components of $G$. -/
theorem cayleyScattering_eq_zero_of_connectedComponentMk_ne (Z0 : ℝ)
    {G : SimpleGraph V} {B : Matrix V V ℝ} (hB : B.IsSymm)
    (hsupp : B.IsGraphSupported G) {i j : V}
    (hne : G.connectedComponentMk i ≠ G.connectedComponentMk j) :
    cayleyScattering Z0 B i j = 0 :=
  cayleyScattering_eq_zero_of_partition_ne Z0 hB G.connectedComponentMk
    (fun _ _ hab ↦ hsupp.eq_zero_of_connectedComponentMk_ne hab) hne

/-- Inverse Cayley transform recovering the real susceptance matrix
$\mathbf{B} = \Re(-j Z_0^{-1} (\mathbf{I} - \boldsymbol{\Theta})(\mathbf{I} +
\boldsymbol{\Theta})^{-1})$ from a scattering matrix $\boldsymbol{\Theta}$ (\eqref{eq:T(B)}). -/
@[expose] noncomputable def invCayleySusceptance (Z0 : ℝ) (Θ : Matrix V V ℂ) : Matrix V V ℝ :=
  ((-Complex.I / (Z0 : ℂ)) • ((1 - Θ) * (1 + Θ)⁻¹)).map Complex.re

/-- Unfolding lemma for `invCayleySusceptance`. -/
theorem invCayleySusceptance_def (Z0 : ℝ) (Θ : Matrix V V ℂ) :
    invCayleySusceptance Z0 Θ =
      ((-Complex.I / (Z0 : ℂ)) • ((1 - Θ) * (1 + Θ)⁻¹)).map Complex.re :=
  rfl

private lemma commute_one_sub_one_add_inv (Θ : Matrix V V ℂ) :
    Commute (1 - Θ) (1 + Θ)⁻¹ := by
  rcases Matrix.nonsing_inv_cancel_or_zero (A := 1 + Θ) with ⟨hL, hR⟩ | h0
  · calc
      (1 - Θ) * (1 + Θ)⁻¹ = ((1 + Θ)⁻¹ * (1 + Θ)) * ((1 - Θ) * (1 + Θ)⁻¹) := by
        rw [hL, Matrix.one_mul]
      _ = (1 + Θ)⁻¹ * (((1 + Θ) * (1 - Θ)) * (1 + Θ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 + Θ)⁻¹ * ((1 - Θ) * ((1 + Θ) * (1 + Θ)⁻¹)) := by
        rw [(commute_one_add_one_sub Θ).eq]; simp only [Matrix.mul_assoc]
      _ = (1 + Θ)⁻¹ * (1 - Θ) := by rw [hR, Matrix.mul_one]
  · rw [h0]; exact Commute.zero_right _

/-- Complex symmetry $\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$ implies real symmetry
$\mathbf{B}^T = \mathbf{B}$ of `invCayleySusceptance`. -/
theorem invCayleySusceptance_isSymm (Z0 : ℝ) {Θ : Matrix V V ℂ} (hΘ : Θ.IsSymm) :
    (invCayleySusceptance Z0 Θ).IsSymm := by
  ext i j
  simp only [invCayleySusceptance_def, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hT : ((1 - Θ) * (1 + Θ)⁻¹)ᵀ = (1 - Θ) * (1 + Θ)⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, hΘ.eq]
    exact (commute_one_sub_one_add_inv Θ).symm.eq
  exact congrArg ((-Complex.I / (Z0 : ℂ)) * ·) (congrFun (congrFun hT i) j)

/-- Right inverse property of `invCayleySusceptance`: for $Z_0 \ne 0$ and any complex symmetric
unitary matrix $\boldsymbol{\Theta}$ with $\det(\mathbf{I} + \boldsymbol{\Theta}) \ne 0$,
$\boldsymbol{\Theta}(Z_0, \mathbf{B}(\boldsymbol{\Theta})) = \boldsymbol{\Theta}$. -/
theorem cayleyScattering_invCayleySusceptance {Z0 : ℝ} (hZ0 : Z0 ≠ 0)
    {Θ : Matrix V V ℂ} (hΘ_unit : Θ ∈ Matrix.unitaryGroup V ℂ) (hΘ_symm : Θ.IsSymm)
    (hu : IsUnit (1 + Θ).det) :
    cayleyScattering Z0 (invCayleySusceptance Z0 Θ) = Θ := by
  set C : Matrix V V ℂ := (-Complex.I / (Z0 : ℂ)) • ((1 - Θ) * (1 + Θ)⁻¹)
  have hΘ_mul_star : Θ * Θᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hΘ_unit
  have hΘ_star_mul : Θᴴ * Θ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hΘ_unit
  have h1p_star : (1 + Θᴴ) * Θ = 1 + Θ := by
    rw [add_mul, one_mul, hΘ_star_mul, add_comm]
  have h1m_star : Θ * (1 - Θᴴ) = -(1 - Θ) := by
    rw [mul_sub, mul_one, hΘ_mul_star, neg_sub]
  have hu_star : IsUnit (1 + Θᴴ).det := by
    rw [← Matrix.conjTranspose_one, ← Matrix.conjTranspose_add, Matrix.det_conjTranspose]
    exact hu.star
  have hinv_star : (1 + Θᴴ)⁻¹ = Θ * (1 + Θ)⁻¹ := by
    have hmul : (1 + Θᴴ) * (Θ * (1 + Θ)⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, h1p_star, Matrix.mul_nonsing_inv _ hu]
    calc
      (1 + Θᴴ)⁻¹ = (1 + Θᴴ)⁻¹ * ((1 + Θᴴ) * (Θ * (1 + Θ)⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = ((1 + Θᴴ)⁻¹ * (1 + Θᴴ)) * (Θ * (1 + Θ)⁻¹) := by rw [Matrix.mul_assoc]
      _ = Θ * (1 + Θ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hu_star, Matrix.one_mul]
  have hΘ_comm_inv : Commute Θ (1 + Θ)⁻¹ := by
    have hcomm1 : Commute Θ (1 + Θ) := by
      unfold Commute SemiconjBy
      rw [mul_add, add_mul, mul_one, one_mul]
    exact (nonsing_inv_mul_comm_of_commute hcomm1.symm hu).symm
  have hC_star : Cᴴ = C := by
    have hscal : star (-Complex.I / (Z0 : ℂ)) = Complex.I / (Z0 : ℂ) := by
      simp [div_eq_mul_inv]
    rw [Matrix.conjTranspose_smul, hscal, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, hinv_star,
      hΘ_comm_inv.eq, Matrix.mul_assoc, h1m_star, Matrix.mul_neg,
      (commute_one_sub_one_add_inv Θ).symm.eq, smul_neg, ← neg_smul, ← neg_div]
  have hC_trans : Cᵀ = C := by
    ext i j
    have hT : ((1 - Θ) * (1 + Θ)⁻¹)ᵀ = (1 - Θ) * (1 + Θ)⁻¹ := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, hΘ_symm.eq]
      exact (commute_one_sub_one_add_inv Θ).symm.eq
    simp only [C, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact congrArg ((-Complex.I / (Z0 : ℂ)) * ·) (congrFun (congrFun hT i) j)
  have hofReal : ofRealMatrix (invCayleySusceptance Z0 Θ) = C := by
    ext i j
    have hconj : star (C i j) = C i j := by
      have h1 := congrFun (congrFun hC_star j) i
      have h2 := congrFun (congrFun hC_trans i) j
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h1.trans h2
    simp only [ofRealMatrix_apply, invCayleySusceptance_def, Matrix.map_apply]
    exact Complex.conj_eq_iff_re.mp hconj
  have hZ0c : (Z0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ0
  have hIB : (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ) =
      (1 - Θ) * (1 + Θ)⁻¹ := by
    rw [hofReal, smul_smul]
    have h1 : (Complex.I * (Z0 : ℂ)) * (-Complex.I / (Z0 : ℂ)) = 1 := by
      calc
        (Complex.I * (Z0 : ℂ)) * (-Complex.I / (Z0 : ℂ)) =
            -(Complex.I * Complex.I) * ((Z0 : ℂ) / (Z0 : ℂ)) := by ring
        _ = 1 := by simp [div_self hZ0c]
    rw [h1, one_smul]
  have hP : 1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ) =
      (2 : ℂ) • (1 + Θ)⁻¹ := by
    rw [hIB]
    calc
      (1 : Matrix V V ℂ) + (1 - Θ) * (1 + Θ)⁻¹ =
          (1 + Θ) * (1 + Θ)⁻¹ + (1 - Θ) * (1 + Θ)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((1 + Θ) + (1 - Θ)) * (1 + Θ)⁻¹ := by rw [← add_mul]
      _ = (2 : ℂ) • (1 + Θ)⁻¹ := by
        have h2 : (1 + Θ) + (1 - Θ) = (2 : ℂ) • (1 : Matrix V V ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]; norm_num
        rw [h2, smul_mul_assoc, Matrix.one_mul]
  have hM : 1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ) =
      ((2 : ℂ) • Θ) * (1 + Θ)⁻¹ := by
    rw [hIB]
    calc
      (1 : Matrix V V ℂ) - (1 - Θ) * (1 + Θ)⁻¹ =
          (1 + Θ) * (1 + Θ)⁻¹ - (1 - Θ) * (1 + Θ)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((1 + Θ) - (1 - Θ)) * (1 + Θ)⁻¹ := by rw [← sub_mul]
      _ = ((2 : ℂ) • Θ) * (1 + Θ)⁻¹ := by
        have h2 : (1 + Θ) - (1 - Θ) = (2 : ℂ) • Θ := by
          ext i j; simp [two_mul]
        rw [h2]
  have hPM : (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ)) * Θ =
      1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ) := by
    rw [hP, hM, smul_mul_assoc, ← hΘ_comm_inv.eq, ← smul_mul_assoc]
  have huB := isUnit_det_one_add_I_smul Z0 (invCayleySusceptance_isSymm Z0 hΘ_symm)
  calc
    cayleyScattering Z0 (invCayleySusceptance Z0 Θ) =
        (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ))⁻¹ *
          ((1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ)) * Θ) := by
      rw [cayleyScattering_def, hPM]
    _ = ((1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ))⁻¹ *
          (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix (invCayleySusceptance Z0 Θ))) * Θ := by
      rw [Matrix.mul_assoc]
    _ = Θ := by rw [Matrix.nonsing_inv_mul _ huB, Matrix.one_mul]

private lemma one_add_cayleyScattering_eq (Z0 : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    1 + cayleyScattering Z0 B =
      (2 : ℂ) • (1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B)⁻¹ := by
  set P := 1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B
  set M := 1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B
  have hu : IsUnit P.det := isUnit_det_one_add_I_smul Z0 hB
  have hPM : P + M = (2 : ℂ) • (1 : Matrix V V ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [P, M, hij]
    norm_num
  calc
    1 + cayleyScattering Z0 B = P⁻¹ * P + P⁻¹ * M := by
      rw [cayleyScattering_def, Matrix.nonsing_inv_mul _ hu]
    _ = P⁻¹ * (P + M) := by rw [← Matrix.mul_add]
    _ = P⁻¹ * ((2 : ℂ) • (1 : Matrix V V ℂ)) := by rw [hPM]
    _ = (2 : ℂ) • P⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]

/-- Invertibility of $\mathbf{I} + \boldsymbol{\Theta}(\mathbf{B})$ for real symmetric
$\mathbf{B}$. -/
theorem isUnit_one_add_cayleyScattering (Z0 : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    IsUnit (1 + cayleyScattering Z0 B).det := by
  set P := 1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B
  have hu : IsUnit P.det := isUnit_det_one_add_I_smul Z0 hB
  have hdet_inv : IsUnit P⁻¹.det := by
    have h1 : P⁻¹.det * P.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hu, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at h1
  rw [one_add_cayleyScattering_eq Z0 hB, Matrix.det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)).mul hdet_inv

/-- Left inverse property of `invCayleySusceptance`: for $Z_0 \ne 0$ and any real symmetric
$\mathbf{B}$, $\mathbf{B}(\boldsymbol{\Theta}(Z_0, \mathbf{B})) = \mathbf{B}$. -/
theorem invCayleySusceptance_cayleyScattering {Z0 : ℝ} (hZ0 : Z0 ≠ 0) {B : Matrix V V ℝ}
    (hB : B.IsSymm) :
    invCayleySusceptance Z0 (cayleyScattering Z0 B) = B := by
  set P := 1 + (Complex.I * (Z0 : ℂ)) • ofRealMatrix B
  set M := 1 - (Complex.I * (Z0 : ℂ)) • ofRealMatrix B
  have hu : IsUnit P.det := isUnit_det_one_add_I_smul Z0 hB
  have hu_sum : IsUnit (1 + cayleyScattering Z0 B).det :=
    isUnit_one_add_cayleyScattering Z0 hB
  have hprod_one : (1 + cayleyScattering Z0 B) * ((1 / 2 : ℂ) • P) = 1 := by
    rw [one_add_cayleyScattering_eq Z0 hB, smul_mul_assoc, Matrix.mul_smul, smul_smul,
      Matrix.nonsing_inv_mul _ hu]
    norm_num
  have hinv_eq : (1 + cayleyScattering Z0 B)⁻¹ = (1 / 2 : ℂ) • P := by
    calc
      (1 + cayleyScattering Z0 B)⁻¹ =
          (1 + cayleyScattering Z0 B)⁻¹ *
            ((1 + cayleyScattering Z0 B) * ((1 / 2 : ℂ) • P)) := by
        rw [hprod_one, Matrix.mul_one]
      _ = ((1 + cayleyScattering Z0 B)⁻¹ * (1 + cayleyScattering Z0 B)) *
            ((1 / 2 : ℂ) • P) := by
        rw [Matrix.mul_assoc]
      _ = (1 / 2 : ℂ) • P := by
        rw [Matrix.nonsing_inv_mul _ hu_sum, Matrix.one_mul]
  have hsub_eq : 1 - cayleyScattering Z0 B =
      ((2 * Complex.I * (Z0 : ℂ)) • ofRealMatrix B) * P⁻¹ := by
    have hPM : P - M = (2 * Complex.I * (Z0 : ℂ)) • ofRealMatrix B := by
      ext i j
      simp [P, M]
      ring
    calc
      1 - cayleyScattering Z0 B = P * P⁻¹ - M * P⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hu, cayleyScattering_eq_mul_inv Z0 hB]
      _ = (P - M) * P⁻¹ := by rw [← sub_mul]
      _ = ((2 * Complex.I * (Z0 : ℂ)) • ofRealMatrix B) * P⁻¹ := by rw [hPM]
  have hmul_eq : (1 - cayleyScattering Z0 B) * (1 + cayleyScattering Z0 B)⁻¹ =
      (Complex.I * (Z0 : ℂ)) • ofRealMatrix B := by
    rw [hsub_eq, hinv_eq, Matrix.mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_one, smul_smul]
    congr 1
    ring
  have hZ0c : (Z0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ0
  have h1 : (-Complex.I / (Z0 : ℂ)) * (Complex.I * (Z0 : ℂ)) = 1 := by
    calc
      (-Complex.I / (Z0 : ℂ)) * (Complex.I * (Z0 : ℂ)) =
          -(Complex.I * Complex.I) * ((Z0 : ℂ) / (Z0 : ℂ)) := by ring
      _ = 1 := by simp [div_self hZ0c]
  rw [invCayleySusceptance_def, hmul_eq, smul_smul, h1, one_smul]
  ext i j
  simp

end Cayley

end Papers.arxiv_2305_05013
