module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.BlockFramework
public import Papers.arxiv_2303_07302.Defs
public import Papers.arxiv_2303_07302.SmallBlocks4Q

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Shared Kernel Engine for 8-Qubit Problem 1

This module provides the core `Fin 8` Problem 1 interface and pure-`Nat` GMP kernel reflection
engine used by all three `8`-qubit Problem 1 proofs (`grid2x4Pair ≤ 7`, `grid2x4DiagPair ≤ 6`,
`alteredGridDiagTurnPair ≤ 6`):

- `p1Equiv8`, `SolvesP1At`, `solvesProblem1_of_solvesP1At`, `solvesP1At_of_mul_right`,
  `solvesP1At_of_circuit_pre`, and `solvesP1At_of_aut`.
- `IsRCEF8` and `exists_rcef8_mul_right`: `8 × 4` reduced column-echelon form on `Fin 8`.
- `p1ForceN`, `p1Xor4`, `pow24`, `M8`, `applyGate8`, `applyOpCode8`, `validOpCode`,
  `buildLayer_of_validOpCode`, and `solvesP1At_of_opCodeList`.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## `Fin 8 ≃ Fin 4 ⊕ Fin 4` and `SolvesP1At` -/

/-- Canonical equivalence `Fin 8 ≃ Fin 4 ⊕ Fin 4` mapping `0..3` to `Sum.inl` and `4..7` to
`Sum.inr`. -/
@[expose] def p1Equiv8 : Fin 8 ≃ Fin 4 ⊕ Fin 4 where
  toFun i := if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 4, by omega⟩
  invFun
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr a => ⟨a.val + 4, by omega⟩
  left_inv i := by
    by_cases h : i.val < 4
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
  right_inv x := by
    cases x with
    | inl a =>
      have h : a.val < 4 := a.isLt
      simp only [h, ↓reduceDIte]
    | inr a =>
      have h : ¬(a.val + 4 < 4) := by omega
      simp only [h, ↓reduceDIte, Nat.add_sub_cancel]

theorem p1Equiv8_symm_inl (a : Fin 4) : (p1Equiv8.symm (Sum.inl a)).val = a.val := by rfl

theorem p1Equiv8_symm_inr (a : Fin 4) : (p1Equiv8.symm (Sum.inr a)).val = a.val + 4 := by rfl

theorem p1Equiv8_apply_lt {i : Fin 8} (h : i.val < 4) : p1Equiv8 i = Sum.inl ⟨i.val, h⟩ := by
  simp [p1Equiv8, h]

theorem p1Equiv8_apply_ge {i : Fin 8} (h : 4 ≤ i.val) :
    p1Equiv8 i = Sum.inr ⟨i.val - 4, by omega⟩ := by
  have hnot : ¬(i.val < 4) := by omega
  simp [p1Equiv8, hnot]

theorem p1Equiv8_apply_val (i : Fin 8) :
    p1Equiv8 i = if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 4, by omega⟩ :=
  rfl

theorem p1Equiv8_symm_apply_inl (a : Fin 4) : p1Equiv8.symm (Sum.inl a) = ⟨a.val, by omega⟩ :=
  rfl

theorem p1Equiv8_symm_apply_inr (a : Fin 4) :
    p1Equiv8.symm (Sum.inr a) = ⟨a.val + 4, by omega⟩ :=
  rfl

/-- `SolvesP1At G B d` holds when an `8 × 4` binary matrix `B` (reindexed to `Fin 4 ⊕ Fin 4` via
`p1Equiv8`) has its bottom 4 rows (`4..7`) zeroed by some circuit on `G` of depth `≤ d`. -/
def SolvesP1At (G : SimpleGraph (Fin 4 ⊕ Fin 4))
    (B : Matrix (Fin 8) (Fin 4) (ZMod 2)) (d : ℕ) : Prop :=
  ∃ C : CNOTCircuit G, C.depth ≤ d ∧
    ∀ a j : Fin 4, (C.toMatrix * B.submatrix p1Equiv8.symm id) (Sum.inr a) j = 0

theorem solvesP1At_iff (G : SimpleGraph (Fin 4 ⊕ Fin 4))
    (B : Matrix (Fin 8) (Fin 4) (ZMod 2)) (d : ℕ) :
    SolvesP1At G B d ↔
      ∃ C : CNOTCircuit G, C.depth ≤ d ∧
        ∀ a j : Fin 4, (C.toMatrix * B.submatrix p1Equiv8.symm id) (Sum.inr a) j = 0 :=
  Iff.rfl

theorem solvesP1At_mono {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    {B : Matrix (Fin 8) (Fin 4) (ZMod 2)} {d₁ d₂ : ℕ}
    (h : SolvesP1At G B d₁) (hd : d₁ ≤ d₂) : SolvesP1At G B d₂ := by
  rw [solvesP1At_iff] at h ⊢
  rcases h with ⟨C, hlen, hz⟩
  exact ⟨C, le_trans hlen hd, hz⟩

private theorem rank_submatrix_row_equiv {α β γ : Type*} [Fintype γ]
    (e : α ≃ β) (B : Matrix β γ (ZMod 2)) : (B.submatrix e id).rank = B.rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : (β → ZMod 2) ≃ₗ[ZMod 2] (α → ZMod 2) := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e
  have hcomp : (B.submatrix e id).mulVecLin = f.toLinearMap.comp B.mulVecLin := by
    ext v i; rfl
  change Module.finrank (ZMod 2) (LinearMap.range (B.submatrix e id).mulVecLin) =
    Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin)
  rw [hcomp, LinearMap.range_comp]
  exact LinearEquiv.finrank_map_eq f (LinearMap.range B.mulVecLin)

theorem solvesProblem1_of_solvesP1At {G : SimpleGraph (Fin 4 ⊕ Fin 4)} {d : ℕ}
    (h : ∀ B : Matrix (Fin 8) (Fin 4) (ZMod 2), B.rank = 4 → SolvesP1At G B d) :
    SolvesProblem1 G d := by
  rw [solvesProblem1_iff]
  intro B hB
  let B' : Matrix (Fin 8) (Fin 4) (ZMod 2) := B.submatrix p1Equiv8 id
  have hB'_rank : B'.rank = 4 := (rank_submatrix_row_equiv p1Equiv8 B).trans hB
  have hsol := h B' hB'_rank
  rw [solvesP1At_iff] at hsol
  have hsub : B'.submatrix p1Equiv8.symm id = B := by ext x j; simp [B']
  rwa [hsub] at hsol

theorem solvesP1At_of_mul_right {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    {B : Matrix (Fin 8) (Fin 4) (ZMod 2)} {R : Matrix (Fin 4) (Fin 4) (ZMod 2)} {d : ℕ}
    (hR : IsUnit R) (h : SolvesP1At G (B * R) d) : SolvesP1At G B d := by
  rw [solvesP1At_iff] at h ⊢
  rcases h with ⟨C, hd, hz⟩
  rcases hR with ⟨uR, huR⟩
  refine ⟨C, hd, fun a j ↦ ?_⟩
  have hsub : (B * R).submatrix p1Equiv8.symm id = B.submatrix p1Equiv8.symm id * R := by
    ext x k; simp [Matrix.mul_apply]
  rw [hsub, ← Matrix.mul_assoc] at hz
  have hprod : C.toMatrix * B.submatrix p1Equiv8.symm id =
      (C.toMatrix * B.submatrix p1Equiv8.symm id * R) * uR.inv := by
    rw [Matrix.mul_assoc, ← huR, uR.val_inv, Matrix.mul_one]
  rw [hprod, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hz a k, zero_mul]

theorem solvesP1At_of_circuit_pre {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    {B : Matrix (Fin 8) (Fin 4) (ZMod 2)} {d₀ d₁ : ℕ}
    (C₀ : CNOTCircuit G) (hC₀ : C₀.depth ≤ d₀)
    (h : SolvesP1At G ((C₀.toMatrix * B.submatrix p1Equiv8.symm id).submatrix p1Equiv8 id) d₁) :
    SolvesP1At G B (d₀ + d₁) := by
  rw [solvesP1At_iff] at h ⊢
  rcases h with ⟨C₁, hC₁, hz⟩
  refine ⟨C₀.append C₁, by rw [CNOTCircuit.depth_append]; omega, fun a j ↦ ?_⟩
  rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc]
  have hsub :
      ((C₀.toMatrix * B.submatrix p1Equiv8.symm id).submatrix p1Equiv8 id).submatrix
        p1Equiv8.symm id = C₀.toMatrix * B.submatrix p1Equiv8.symm id := by
    ext x k; simp
  rw [hsub] at hz
  exact hz a j

/-- Transport `SolvesP1At` across a graph automorphism `σ : G ≃g G` that maps bottom qubits
(`Sum.inr`) to bottom qubits. -/
theorem solvesP1At_of_aut {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    (σ : G ≃g G) (hσ : ∀ a : Fin 4, ∃ b : Fin 4, σ (Sum.inr a) = Sum.inr b)
    {B : Matrix (Fin 8) (Fin 4) (ZMod 2)} {d : ℕ}
    (h : SolvesP1At G
      (B.submatrix (p1Equiv8.trans (σ.toEquiv.symm.trans p1Equiv8.symm)) id) d) :
    SolvesP1At G B d := by
  rw [solvesP1At_iff] at h ⊢
  rcases h with ⟨C, hd, hz⟩
  refine ⟨C.mapIso σ.symm, by rw [CNOTCircuit.depth_mapIso]; exact hd, fun a j ↦ ?_⟩
  obtain ⟨b, hb⟩ := hσ a
  have hmat : (C.mapIso σ.symm).toMatrix =
      Matrix.reindex σ.toEquiv.symm σ.toEquiv.symm C.toMatrix :=
    CNOTCircuit.toMatrix_mapIso σ.symm C
  rw [hmat, Matrix.mul_apply]
  have hsum :
      ∑ k : Fin 4 ⊕ Fin 4,
        (Matrix.reindex σ.toEquiv.symm σ.toEquiv.symm C.toMatrix) (Sum.inr a) k *
          (B.submatrix p1Equiv8.symm id) k j =
      ∑ k : Fin 4 ⊕ Fin 4,
        C.toMatrix (Sum.inr b) k *
          ((B.submatrix (p1Equiv8.trans (σ.toEquiv.symm.trans p1Equiv8.symm)) id).submatrix
            p1Equiv8.symm id) k j := by
    rw [← Equiv.sum_comp σ.toEquiv.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : σ.toEquiv.symm.symm (Sum.inr a) = Sum.inr b := hb
    have h2 : σ.toEquiv.symm.symm (σ.toEquiv.symm k) = k := σ.toEquiv.apply_symm_apply k
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply, id_eq, h1, h2]
  rw [hsum]
  exact hz b j

/-! ## `8 × 4` Reduced Column-Echelon Form (`IsRCEF8`) -/

/-- `8 × 4` reduced column-echelon form on `Fin 8` with strictly increasing pivot rows
`piv : Fin 4 → Fin 8`. -/
def IsRCEF8 (M : Matrix (Fin 8) (Fin 4) (ZMod 2)) (piv : Fin 4 → Fin 8) : Prop :=
  StrictMono piv ∧
  (∀ j k : Fin 4, M (piv j) k = if j = k then 1 else 0) ∧
  (∀ (i : Fin 8) (j : Fin 4), i < piv j → M i j = 0)

theorem isRCEF8_iff (M : Matrix (Fin 8) (Fin 4) (ZMod 2)) (piv : Fin 4 → Fin 8) :
    IsRCEF8 M piv ↔
      StrictMono piv ∧
      (∀ j k : Fin 4, M (piv j) k = if j = k then 1 else 0) ∧
      (∀ (i : Fin 8) (j : Fin 4), i < piv j → M i j = 0) :=
  Iff.rfl

private theorem zmod2_ne_zero_iff_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x
  · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (zero_ne_one h).elim⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

/-- Every rank-4 `8 × 4` binary matrix can be put into `IsRCEF8` via right multiplication by an
invertible `4 × 4` binary matrix `R`. -/
theorem exists_rcef8_mul_right (B : Matrix (Fin 8) (Fin 4) (ZMod 2)) (hB : B.rank = 4) :
    ∃ (R : Matrix (Fin 4) (Fin 4) (ZMod 2)) (piv : Fin 4 → Fin 8),
      IsUnit R ∧ IsRCEF8 (B * R) piv := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let row : Fin 8 → (Fin 4 → ZMod 2) := fun i j ↦ B i j
  let isPiv : Fin 8 → Prop := fun i ↦
    row i ∉ Submodule.span (ZMod 2) (Set.range fun r : {r : Fin 8 // r < i} ↦ row r.1)
  classical
  let pivSet : Finset (Fin 8) := Finset.univ.filter isPiv
  have hpiv_li : LinearIndependent (ZMod 2) (fun x : pivSet ↦ row x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex : ∃ x : pivSet, c x ≠ 0 := by
      by_contra hall; push Not at hall; exact hne hall
    let nz : Finset pivSet := Finset.univ.filter fun x ↦ c x ≠ 0
    have hnz_ne : nz.Nonempty := by
      rcases hex with ⟨x, hx⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image nz (fun x : pivSet ↦ x.1) hnz_ne
    have hcm1 : c m = 1 := (zmod2_ne_zero_iff_one _).mp (Finset.mem_filter.mp hm_mem).2
    have hrow_m : row m.1 = ∑ x ∈ nz.erase m, c x • row x.1 := by
      have hsum_nz : ∑ x ∈ nz, c x • row x.1 = 0 := by
        rw [← hc]
        refine Finset.sum_subset (Finset.subset_univ nz) fun x _ hx ↦ ?_
        have h0 : c x = 0 := by
          by_contra h'; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        rw [h0, zero_smul]
      rw [← Finset.add_sum_erase _ _ hm_mem, hcm1, one_smul] at hsum_nz
      have hadd := congrArg (fun v ↦ v + ∑ x ∈ nz.erase m, c x • row x.1) hsum_nz
      have hdbl : ∀ v : Fin 4 → ZMod 2, v + v = 0 := fun v ↦ by
        ext j; have hx : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> rfl
        exact hx (v j)
      rw [add_assoc, hdbl, add_zero, zero_add] at hadd
      exact hadd
    have hm_piv : isPiv m.1 := (Finset.mem_filter.mp m.2).2
    apply hm_piv
    rw [hrow_m]
    refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ ?_
    have hx_lt : x.1 < m.1 := lt_of_le_of_ne (hm_max x (Finset.mem_of_mem_erase hx))
      (fun heq ↦ (Finset.ne_of_mem_erase hx) (Subtype.ext heq))
    exact Submodule.subset_span ⟨⟨x.1, hx_lt⟩, rfl⟩
  have hspan_le : ∀ i : Fin 8,
      row i ∈ Submodule.span (ZMod 2)
        (Set.range fun x : {x : Fin 8 // x ∈ pivSet ∧ x ≤ i} ↦ row x.1) := by
    intro i
    induction h : i.val using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      by_cases hp : isPiv i
      · exact Submodule.subset_span
          ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, le_rfl⟩, rfl⟩
      · have hmem : row i ∈ Submodule.span (ZMod 2)
            (Set.range fun r : {r : Fin 8 // r < i} ↦ row r.1) := by
          unfold isPiv at hp; push Not at hp; exact hp
        refine Submodule.span_le.mpr ?_ hmem
        rintro _ ⟨⟨r, hr⟩, rfl⟩
        have hsub := ih r.val (by omega) r rfl
        refine Submodule.span_mono ?_ hsub
        rintro _ ⟨⟨x, hx_piv, hx_le⟩, rfl⟩
        exact ⟨⟨x, hx_piv, hx_le.trans (le_of_lt hr)⟩, rfl⟩
  have hfull_span : Submodule.span (ZMod 2) (Set.range fun x : pivSet ↦ row x.1) = ⊤ := by
    have hBT : B.transpose.rank = 4 := (Matrix.rank_transpose B).trans hB
    have hrange_top : LinearMap.range B.transpose.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hBT)
    apply le_antisymm le_top
    rw [← hrange_top]
    rintro _ ⟨v, rfl⟩
    have hv : B.transpose.mulVec v = ∑ i : Fin 8, v i • row i := by
      ext j
      change (∑ x : Fin 8, B x j * v x) = _
      simp [row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [Matrix.mulVecLin_apply, hv]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.span_mono ?_ (hspan_le i)
    rintro _ ⟨⟨x, hx, _⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let bas : Module.Basis pivSet (ZMod 2) (Fin 4 → ZMod 2) :=
    Module.Basis.mk hpiv_li (le_of_eq hfull_span.symm)
  have hcard : pivSet.card = 4 := by
    have h1 := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun, Fintype.card_coe] at h1
    exact h1.symm
  let oiso : Fin 4 ≃o pivSet := pivSet.orderIsoOfFin hcard
  let piv : Fin 4 → Fin 8 := fun j ↦ (oiso j).1
  have hpiv_strict : StrictMono piv := fun a b hab ↦ oiso.strictMono hab
  let P : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun j k ↦ row (piv j) k
  have hP_li : LinearIndependent (ZMod 2) (fun j : Fin 4 ↦ fun k : Fin 4 ↦ P j k) := by
    have hcomp : (fun j : Fin 4 ↦ fun k : Fin 4 ↦ P j k) = (fun x : pivSet ↦ row x.1) ∘ oiso := rfl
    rw [hcomp]
    exact hpiv_li.comp oiso oiso.injective
  have hP_unit : IsUnit P := by
    have hinj : Function.Injective P.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hsum : ∑ j : Fin 4, v j • (fun k : Fin 4 ↦ P j k) = 0 := by
        ext k
        have hk := congrFun hv k
        change (∑ j : Fin 4, P j k * v j) = 0 at hk
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk
      ext j
      exact Fintype.linearIndependent_iff.mp hP_li v hsum j
    have hsurj : Function.Surjective P.transpose.mulVecLin :=
      (LinearMap.injective_iff_surjective (f := P.transpose.mulVecLin)).mp hinj
    let e := LinearEquiv.ofBijective P.transpose.mulVecLin ⟨hinj, hsurj⟩
    let Q : Matrix (Fin 4) (Fin 4) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    have h1 : P.transpose * Q = 1 := by
      ext i j
      have h := congrFun (e.apply_symm_apply (Pi.single j 1)) i
      change (P.transpose.mulVec (e.symm (Pi.single j 1))) i =
        (Pi.single j (1 : ZMod 2) : Fin 4 → ZMod 2) i at h
      simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply,
        Pi.single_apply, Matrix.one_apply] using h
    have h2 : Q * P.transpose = 1 := by
      ext i j
      have h := congrFun (e.symm_apply_apply (Pi.single j 1)) i
      have hcol : e (Pi.single j 1) = fun k ↦ P.transpose k j := by
        ext k; change (P.transpose.mulVec (Pi.single j 1)) k = P.transpose k j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol] at h
      have hlin : e.symm (fun k ↦ P.transpose k j) = Q.mulVec (fun k ↦ P.transpose k j) :=
        (LinearMap.congr_fun (Matrix.toLin'_toMatrix' e.symm.toLinearMap) _).symm
      rw [hlin] at h
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h
    have hunitT : IsUnit P.transpose := ⟨⟨P.transpose, Q, h1, h2⟩, rfl⟩
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunitT
  rcases hP_unit with ⟨uP, huP⟩
  let R : Matrix (Fin 4) (Fin 4) (ZMod 2) := uP.inv
  have hPR : P * R = 1 := by rw [← huP]; exact uP.val_inv
  refine ⟨R, piv, ⟨uP⁻¹, rfl⟩, hpiv_strict, ?_, ?_⟩
  · intro j k
    have h := congrFun (congrFun hPR j) k
    simpa [P, row, Matrix.mul_apply, Matrix.one_apply] using h
  · intro i j hij
    have hmem := hspan_le i
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    have hBR : (B * R) i j = ∑ k : Fin 4, row i k * R k j := rfl
    rw [hBR, ← hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hmul : ∑ k : Fin 4, c x * row x.1 k * R k j = c x * ∑ k : Fin 4, row x.1 k * R k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul]
    let m : Fin 4 := oiso.symm ⟨x.1, x.2.1⟩
    have hm_piv : piv m = x.1 := by simp [piv, m]
    have hmj : m ≠ j := by
      intro heq; subst heq; exact absurd (hm_piv ▸ x.2.2) (not_le_of_gt hij)
    have hrow_x : ∑ k : Fin 4, row x.1 k * R k j = (P * R) m j := by
      rw [← hm_piv]; rfl
    rw [hrow_x, hPR, Matrix.one_apply]
    simp [hmj]

/-! ## Fast Pure-`Nat` GMP 8-Row Engine -/

/-- Strict call-by-value `Nat` binder forcing kernel evaluation before passing `x` to `k`. -/
@[expose, inline] def p1ForceN {α : Type*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

theorem p1ForceN_eq {α : Type*} (x : ℕ) (k : ℕ → α) : p1ForceN x k = k x := by
  cases x <;> rfl

/-- Packed 4-bit XOR table row (`16` nibbles in one 64-bit `Nat`). -/
@[expose] def p1Xor4Row : ℕ → ℕ
  | 0 => 0xfedcba9876543210
  | 1 => 0xefcdab8967452301
  | 2 => 0xdcfe98ba54761032
  | 3 => 0xcdef89ab45670123
  | 4 => 0xba98fedc32107654
  | 5 => 0xab89efcd23016745
  | 6 => 0x98badcfe10325476
  | 7 => 0x89abcdef01234567
  | 8 => 0x76543210fedcba98
  | 9 => 0x67452301efcdab89
  | 10 => 0x54761032dcfe98ba
  | 11 => 0x45670123cdef89ab
  | 12 => 0x32107654ba98fedc
  | 13 => 0x23016745ab89efcd
  | 14 => 0x1032547698badcfe
  | _ => 0x0123456789abcdef

/-- Fast GMP 4-bit XOR using `p1Xor4Row` (`16 ^ b`, exponent `< 16`). -/
@[expose, inline] def p1Xor4 (a b : ℕ) : ℕ :=
  (p1Xor4Row a / (16 ^ b)) % 16

theorem p1Xor4_lt (a b : ℕ) : p1Xor4 a b < 16 :=
  Nat.mod_lt _ (by decide)

theorem p1Xor4_eq (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    p1Xor4 a b = ((R4.ofNat a).xor (R4.ofNat b)).toNat := by
  interval_cases a <;> interval_cases b <;> rfl

theorem r4_ofNat_toNat (r : R4) : R4.ofNat r.toNat = r := by
  rcases r with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem r4_toNat_ofNat (a : ℕ) (ha : a < 16) : (R4.ofNat a).toNat = a := by
  interval_cases a <;> rfl

theorem r4_eq_of_toVec {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (h : ∀ j : Fin 4, (R4.ofNat a).toVec j = (R4.ofNat b).toVec j) : a = b := by
  have hr : R4.ofNat a = R4.ofNat b := by
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    interval_cases a <;> interval_cases b
    all_goals first | rfl | (exfalso; revert h0 h1 h2 h3; decide)
  rw [← r4_toNat_ofNat a ha, ← r4_toNat_ofNat b hb, hr]

theorem p1Xor4_self (a : ℕ) (ha : a < 16) : p1Xor4 a a = 0 := by
  interval_cases a <;> rfl

theorem p1Xor4_zero_right (a : ℕ) (ha : a < 16) : p1Xor4 a 0 = a := by
  interval_cases a <;> rfl

theorem p1Xor4_assoc (a b c : ℕ) (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    p1Xor4 (p1Xor4 a b) c = p1Xor4 a (p1Xor4 b c) := by
  apply r4_eq_of_toVec (p1Xor4_lt _ _) (p1Xor4_lt _ _)
  intro j
  rw [p1Xor4_eq _ c (p1Xor4_lt _ _) hc, r4_ofNat_toNat, R4.toVec_xor,
      p1Xor4_eq a b ha hb, r4_ofNat_toNat, R4.toVec_xor,
      p1Xor4_eq a _ ha (p1Xor4_lt _ _), r4_ofNat_toNat, R4.toVec_xor,
      p1Xor4_eq b c hb hc, r4_ofNat_toNat, R4.toVec_xor, add_assoc]

/-- Precomputed powers `2^(24*k)` for `k < 8` (for O(1) unpacking of 8 × 24-bit layer codes). -/
@[expose] def pow24 : ℕ → ℕ
  | 0 => 1
  | 1 => 16777216
  | 2 => 281474976710656
  | 3 => 4722366482869645213696
  | 4 => 79228162514264337593543950336
  | 5 => 1329227995784915872903807060280344576
  | 6 => 22300745198530623141535718272648361505980416
  | _ => 374144419156711147060143317175368453031918731001856

/-- Flat `8`-row binary matrix representation (`8` `ℕ` rows `< 16`) for fast kernel verification. -/
@[ext]
structure M8 where
  /-- Row 0 (`< 16`). -/
  r0 : ℕ
  /-- Row 1 (`< 16`). -/
  r1 : ℕ
  /-- Row 2 (`< 16`). -/
  r2 : ℕ
  /-- Row 3 (`< 16`). -/
  r3 : ℕ
  /-- Row 4 (`< 16`). -/
  r4 : ℕ
  /-- Row 5 (`< 16`). -/
  r5 : ℕ
  /-- Row 6 (`< 16`). -/
  r6 : ℕ
  /-- Row 7 (`< 16`). -/
  r7 : ℕ

/-- Every row of `m : M8` is a valid 4-bit nibble `< 16`. -/
def M8.Lt16 (m : M8) : Prop :=
  m.r0 < 16 ∧ m.r1 < 16 ∧ m.r2 < 16 ∧ m.r3 < 16 ∧
  m.r4 < 16 ∧ m.r5 < 16 ∧ m.r6 < 16 ∧ m.r7 < 16

theorem M8.lt16_iff (m : M8) :
    m.Lt16 ↔ m.r0 < 16 ∧ m.r1 < 16 ∧ m.r2 < 16 ∧ m.r3 < 16 ∧
      m.r4 < 16 ∧ m.r5 < 16 ∧ m.r6 < 16 ∧ m.r7 < 16 :=
  Iff.rfl

/-- Fast row read by `Nat` index `0..7`. -/
@[expose, inline] def M8.getRow (m : M8) (i : ℕ) : ℕ :=
  if Nat.ble i 3 then
    if Nat.ble i 1 then (if Nat.beq i 0 then m.r0 else m.r1)
    else (if Nat.beq i 2 then m.r2 else m.r3)
  else
    if Nat.ble i 5 then (if Nat.beq i 4 then m.r4 else m.r5)
    else (if Nat.beq i 6 then m.r6 else m.r7)

/-- Row read by `Fin 8`. -/
@[expose] def M8.row (m : M8) (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => m.r0
  | 1 => m.r1
  | 2 => m.r2
  | 3 => m.r3
  | 4 => m.r4
  | 5 => m.r5
  | 6 => m.r6
  | _ => m.r7

theorem M8.getRow_eq_row (m : M8) (i : Fin 8) : m.getRow i.val = m.row i := by
  fin_cases i <;> rfl

theorem M8.row_lt16 {m : M8} (hm : m.Lt16) (i : Fin 8) : m.row i < 16 := by
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  fin_cases i <;> assumption

theorem M8.ext_row {m₁ m₂ : M8} (h : ∀ i : Fin 8, m₁.row i = m₂.row i) : m₁ = m₂ := by
  ext
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact h 7

theorem M8.row_0 (m : M8) : m.row 0 = m.r0 := rfl
theorem M8.row_1 (m : M8) : m.row 1 = m.r1 := rfl
theorem M8.row_2 (m : M8) : m.row 2 = m.r2 := rfl
theorem M8.row_3 (m : M8) : m.row 3 = m.r3 := rfl
theorem M8.row_4 (m : M8) : m.row 4 = m.r4 := rfl
theorem M8.row_5 (m : M8) : m.row 5 = m.r5 := rfl
theorem M8.row_6 (m : M8) : m.row 6 = m.r6 := rfl
theorem M8.row_7 (m : M8) : m.row 7 = m.r7 := rfl

/-- Convert `M8` to `Matrix (Fin 8) (Fin 4) (ZMod 2)`. -/
def M8.toMatrix (m : M8) : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  fun i j ↦ (R4.ofNat (m.row i)).toVec j

theorem M8.toMatrix_apply (m : M8) (i : Fin 8) (j : Fin 4) :
    m.toMatrix i j = (R4.ofNat (m.row i)).toVec j := by
  rfl

/-- Convert `Matrix (Fin 8) (Fin 4) (ZMod 2)` to `M8`. -/
def M8.ofMatrix (B : Matrix (Fin 8) (Fin 4) (ZMod 2)) : M8 :=
  ⟨(R4.ofVec (B 0)).toNat, (R4.ofVec (B 1)).toNat, (R4.ofVec (B 2)).toNat, (R4.ofVec (B 3)).toNat,
   (R4.ofVec (B 4)).toNat, (R4.ofVec (B 5)).toNat, (R4.ofVec (B 6)).toNat, (R4.ofVec (B 7)).toNat⟩

theorem M8.ofMatrix_lt16 (B : Matrix (Fin 8) (Fin 4) (ZMod 2)) : (M8.ofMatrix B).Lt16 := by
  have hlt : ∀ r : R4, r.toNat < 16 := fun ⟨b0, b1, b2, b3⟩ ↦ by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact ⟨hlt _, hlt _, hlt _, hlt _, hlt _, hlt _, hlt _, hlt _⟩

theorem M8.toMatrix_ofMatrix (B : Matrix (Fin 8) (Fin 4) (ZMod 2)) :
    (M8.ofMatrix B).toMatrix = B := by
  ext i j
  have h : ∀ v : Fin 4 → ZMod 2, (R4.ofNat (R4.ofVec v).toNat).toVec j = v j := fun v ↦ by
    rw [r4_ofNat_toNat]; exact R4.toVec_ofVec v j
  fin_cases i <;> exact h _

/-- Check whether the bottom 4 rows (`4..7`) of `m : M8` are all zero. -/
@[expose, inline] def M8.botZero (m : M8) : Bool :=
  Nat.beq m.r4 0 && Nat.beq m.r5 0 && Nat.beq m.r6 0 && Nat.beq m.r7 0

theorem M8.botZero_iff (m : M8) (hm : m.Lt16) :
    m.botZero = true ↔ ∀ a j : Fin 4, m.toMatrix (p1Equiv8.symm (Sum.inr a)) j = 0 := by
  have hz0 : ∀ x : ℕ, x < 16 → ((∀ j : Fin 4, (R4.ofNat x).toVec j = 0) ↔ x = 0) := by
    intro x hx
    interval_cases x
    · exact ⟨fun _ ↦ rfl, fun _ j ↦ by fin_cases j <;> rfl⟩
    all_goals
      refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      exfalso; revert h0 h1 h2 h3; decide
  unfold M8.botZero
  simp only [Bool.and_eq_true, Nat.beq_eq]
  rcases hm with ⟨_, _, _, _, h4, h5, h6, h7⟩
  constructor
  · rintro ⟨⟨⟨hr4, hr5⟩, hr6⟩, hr7⟩ a j
    fin_cases a
    · change (R4.ofNat m.r4).toVec j = 0; exact (hz0 _ h4).mpr hr4 j
    · change (R4.ofNat m.r5).toVec j = 0; exact (hz0 _ h5).mpr hr5 j
    · change (R4.ofNat m.r6).toVec j = 0; exact (hz0 _ h6).mpr hr6 j
    · change (R4.ofNat m.r7).toVec j = 0; exact (hz0 _ h7).mpr hr7 j
  · intro hall
    refine ⟨⟨⟨(hz0 _ h4).mp fun j ↦ hall 0 j, (hz0 _ h5).mp fun j ↦ hall 1 j⟩,
      (hz0 _ h6).mp fun j ↦ hall 2 j⟩, (hz0 _ h7).mp fun j ↦ hall 3 j⟩

/-- Strict XOR update of row `t` of `m : M8` by `val`. -/
@[expose, inline] def M8.xorRow (m : M8) (t val : ℕ) : M8 :=
  if Nat.ble t 3 then
    if Nat.ble t 1 then
      if Nat.beq t 0 then p1ForceN (p1Xor4 m.r0 val) fun x ↦ { m with r0 := x }
      else p1ForceN (p1Xor4 m.r1 val) fun x ↦ { m with r1 := x }
    else
      if Nat.beq t 2 then p1ForceN (p1Xor4 m.r2 val) fun x ↦ { m with r2 := x }
      else p1ForceN (p1Xor4 m.r3 val) fun x ↦ { m with r3 := x }
  else
    if Nat.ble t 5 then
      if Nat.beq t 4 then p1ForceN (p1Xor4 m.r4 val) fun x ↦ { m with r4 := x }
      else p1ForceN (p1Xor4 m.r5 val) fun x ↦ { m with r5 := x }
    else
      if Nat.beq t 6 then p1ForceN (p1Xor4 m.r6 val) fun x ↦ { m with r6 := x }
      else p1ForceN (p1Xor4 m.r7 val) fun x ↦ { m with r7 := x }

theorem M8.xorRow_lt16 (m : M8) (hm : m.Lt16) (t val : ℕ) : (m.xorRow t val).Lt16 := by
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold M8.xorRow
  split_ifs <;> simp only [p1ForceN_eq] <;>
    exact ⟨by first | exact p1Xor4_lt _ _ | exact h0,
           by first | exact p1Xor4_lt _ _ | exact h1,
           by first | exact p1Xor4_lt _ _ | exact h2,
           by first | exact p1Xor4_lt _ _ | exact h3,
           by first | exact p1Xor4_lt _ _ | exact h4,
           by first | exact p1Xor4_lt _ _ | exact h5,
           by first | exact p1Xor4_lt _ _ | exact h6,
           by first | exact p1Xor4_lt _ _ | exact h7⟩

theorem M8.xorRow_row (m : M8) (t : Fin 8) (val : ℕ) (i : Fin 8) :
    (m.xorRow t.val val).row i = if i = t then p1Xor4 (m.row t) val else m.row i := by
  unfold M8.xorRow
  fin_cases t <;> fin_cases i <;> simp [M8.row, p1ForceN_eq]

/-- Force evaluation of an `M8` constructor to prevent thunk accumulation across sequential gates
in Lean's call-by-name kernel. -/
@[expose, inline] def p1ForceM8 {α : Type*} (m : M8) (k : M8 → α) : α :=
  match m with
  | ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ => k ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩

theorem p1ForceM8_eq {α : Type*} (m : M8) (k : M8 → α) : p1ForceM8 m k = k m := by
  cases m; rfl

/-- Apply a single 6-bit CNOT gate `g = ctrl + 8 * tgt` (`0` = no-op) to `m : M8`. -/
@[expose, inline] def applyGate8 (g : ℕ) (m : M8) : M8 :=
  p1ForceN g fun g ↦
  if Nat.beq g 0 then m
  else p1ForceN (m.getRow (g % 8)) fun val ↦ m.xorRow (g / 8) val

/-- Apply a packed 24-bit layer code (up to 4 disjoint 6-bit gates) to `m : M8`. -/
@[expose, inline] def applyOpCode8 (code : ℕ) (m : M8) : M8 :=
  p1ForceN code fun code ↦
  if Nat.beq code 0 then m
  else
    p1ForceM8 (applyGate8 (code % 64) m) fun m1 ↦
    p1ForceN (code / 64) fun c1 ↦
    if Nat.beq c1 0 then m1
    else
      p1ForceM8 (applyGate8 (c1 % 64) m1) fun m2 ↦
      p1ForceN (c1 / 64) fun c2 ↦
      if Nat.beq c2 0 then m2
      else
        p1ForceM8 (applyGate8 (c2 % 64) m2) fun m3 ↦
        p1ForceN (c2 / 64) fun c3 ↦
        if Nat.beq c3 0 then m3
        else applyGate8 c3 m3

theorem applyGate8_lt16 (g : ℕ) (m : M8) (hm : m.Lt16) : (applyGate8 g m).Lt16 := by
  unfold applyGate8
  rw [p1ForceN_eq]
  split_ifs
  · exact hm
  · rw [p1ForceN_eq]; exact m.xorRow_lt16 hm _ _

theorem applyOpCode8_lt16 (code : ℕ) (m : M8) (hm : m.Lt16) : (applyOpCode8 code m).Lt16 := by
  unfold applyOpCode8
  simp only [p1ForceN_eq, p1ForceM8_eq]
  split_ifs
  · exact hm
  · exact applyGate8_lt16 _ _ hm
  · exact applyGate8_lt16 _ _ (applyGate8_lt16 _ _ hm)
  · exact applyGate8_lt16 _ _ (applyGate8_lt16 _ _ (applyGate8_lt16 _ _ hm))
  · exact applyGate8_lt16 _ _ (applyGate8_lt16 _ _ (applyGate8_lt16 _ _ (applyGate8_lt16 _ _ hm)))

/-- Check if a 6-bit gate `g` is valid (`g = 0` or `adj (g % 8) (g / 8) = true` with `g < 64`). -/
@[expose] def validGate6 (adj : ℕ → ℕ → Bool) (g : ℕ) : Bool :=
  Nat.beq g 0 || (Nat.ble g 63 && adj (g % 8) (g / 8))

/-- Check whether two 6-bit gates act on disjoint qubits (no-op `0` is disjoint from all). -/
@[expose] def disjGate6 (g₁ g₂ : ℕ) : Bool :=
  Nat.beq g₁ 0 || Nat.beq g₂ 0 ||
    (!Nat.beq (g₁ % 8) (g₂ % 8) && !Nat.beq (g₁ % 8) (g₂ / 8) &&
     !Nat.beq (g₁ / 8) (g₂ % 8) && !Nat.beq (g₁ / 8) (g₂ / 8))

/-- Validate a 24-bit layer code against `adj`: up to 4 pairwise-disjoint valid edges. -/
@[expose] def validOpCode (adj : ℕ → ℕ → Bool) (code : ℕ) : Bool :=
  let g0 := code % 64
  let g1 := (code / 64) % 64
  let g2 := (code / 4096) % 64
  let g3 := code / 262144
  Nat.ble g3 63 &&
  validGate6 adj g0 && validGate6 adj g1 && validGate6 adj g2 && validGate6 adj g3 &&
  disjGate6 g0 g1 && disjGate6 g0 g2 && disjGate6 g0 g3 &&
  disjGate6 g1 g2 && disjGate6 g1 g3 && disjGate6 g2 g3

private theorem applyGate8_toMatrix {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin 8, adj u.val v.val = true → G.Adj (p1Equiv8 u) (p1Equiv8 v))
    (g : ℕ) (hg : validGate6 adj g = true) (hg0 : g ≠ 0) :
    ∃ gt : CNOTGate G,
      gt.ctrl = p1Equiv8 ⟨g % 8, Nat.mod_lt _ (by decide)⟩ ∧
      gt.tgt = p1Equiv8 ⟨g / 8, by
        unfold validGate6 at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, hg0, false_or] at hg
        omega⟩ ∧
      ∀ (m : M8), m.Lt16 →
        (gt.toMatrix * m.toMatrix.submatrix p1Equiv8.symm id).submatrix p1Equiv8 id =
          (applyGate8 g m).toMatrix := by
  unfold validGate6 at hg
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, hg0, false_or] at hg
  let u : Fin 8 := ⟨g % 8, Nat.mod_lt _ (by decide)⟩
  let v : Fin 8 := ⟨g / 8, by omega⟩
  let gt : CNOTGate G := ⟨p1Equiv8 u, p1Equiv8 v, hadj u v hg.2⟩
  refine ⟨gt, rfl, rfl, fun m hm ↦ ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, id_eq]
  rw [CNOTGate.toMatrix_mul_apply]
  have hgb : Nat.beq g 0 = false := Bool.eq_false_iff.mpr fun hc ↦ hg0 (Nat.eq_of_beq_eq_true hc)
  simp only [applyGate8, hgb, Bool.false_eq_true, ↓reduceIte, p1ForceN_eq, M8.toMatrix_apply]
  have hv_eq : g / 8 = v.val := rfl
  have hu_eq : g % 8 = u.val := rfl
  rw [hv_eq, hu_eq, M8.getRow_eq_row, M8.xorRow_row]
  by_cases hi : i = v
  · subst hi
    simp only [gt, ↓reduceIte]
    have hlt_v : m.row v < 16 := m.row_lt16 hm v
    have hlt_u : m.row u < 16 := m.row_lt16 hm u
    rw [p1Xor4_eq _ _ hlt_v hlt_u, r4_ofNat_toNat, R4.toVec_xor]
    simp [M8.toMatrix_apply]
  · have hne : p1Equiv8 i ≠ gt.tgt := fun h ↦ hi (p1Equiv8.injective h)
    simp only [hne, hi, ↓reduceIte]
    simp [M8.toMatrix_apply]

private theorem gateList_to_layer {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    (gs : List (CNOTGate G)) (hpd : gs.Pairwise CNOTGate.Disjoint) :
    ∃ L : CNOTLayer G, ∀ B : Matrix (Fin 4 ⊕ Fin 4) (Fin 4) (ZMod 2),
      L.toMatrix * B = (gs.map CNOTGate.toMatrix).prod * B := by
  let L : CNOTLayer G := ⟨gs, hpd⟩
  refine ⟨L, fun B ↦ ?_⟩
  ext r c
  by_cases h : ∃ g ∈ gs, r = g.tgt
  · rcases h with ⟨g, hg, rfl⟩
    rw [L.toMatrix_mul_apply_of_mem B hg c]
    clear L
    induction gs with
    | nil => cases hg
    | cons g' tl ih =>
      rw [List.pairwise_cons] at hpd
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      rcases List.mem_cons.mp hg with rfl | hmem
      · rw [CNOTGate.toMatrix_mul_apply]
        simp only [↓reduceIte]
        have hnt : ∀ (xs : List (CNOTGate G)) (w : Fin 4 ⊕ Fin 4),
            (∀ x ∈ xs, w ≠ x.tgt) → ((xs.map CNOTGate.toMatrix).prod * B) w c = B w c := by
          intro xs w hw
          induction xs with
          | nil => simp
          | cons x rest ihx =>
            simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
            rw [CNOTGate.toMatrix_mul_apply]
            simp only [hw x (List.mem_cons_self ..), ↓reduceIte]
            exact ihx (fun y hy ↦ hw y (List.mem_cons_of_mem _ hy))
        have hd1 : ∀ g'' ∈ tl, g.tgt ≠ g''.tgt := fun g'' hg'' ↦ by
          have hd := (CNOTGate.disjoint_iff_support g g'').mp (hpd.1 g'' hg'')
          intro heq
          exact Set.disjoint_left.mp hd (by rw [CNOTGate.support_eq]; exact Or.inr rfl)
            (by rw [CNOTGate.support_eq, heq]; exact Or.inr rfl)
        have hd2 : ∀ g'' ∈ tl, g.ctrl ≠ g''.tgt := fun g'' hg'' ↦ by
          have hd := (CNOTGate.disjoint_iff_support g g'').mp (hpd.1 g'' hg'')
          intro heq
          exact Set.disjoint_left.mp hd (by rw [CNOTGate.support_eq]; exact Or.inl rfl)
            (by rw [CNOTGate.support_eq, heq]; exact Or.inr rfl)
        rw [hnt tl g.tgt hd1, hnt tl g.ctrl hd2]
      · have hd := (CNOTGate.disjoint_iff_support g' g).mp (hpd.1 g hmem)
        have hne : g.tgt ≠ g'.tgt := fun heq ↦
          Set.disjoint_left.mp hd (by rw [CNOTGate.support_eq, ← heq]; exact Or.inr rfl)
            (by rw [CNOTGate.support_eq]; exact Or.inr rfl)
        rw [CNOTGate.toMatrix_mul_apply]
        simp only [hne, ↓reduceIte]
        exact ih hpd.2 hmem
  · push Not at h
    rw [L.toMatrix_mul_apply_of_not_tgt B r c h]
    clear L hpd
    induction gs with
    | nil => simp
    | cons g tl ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      rw [CNOTGate.toMatrix_mul_apply]
      simp only [h g (List.mem_cons_self ..), ↓reduceIte]
      exact ih (fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg'))

private theorem disj_of_disjGate6 {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    {g₁ g₂ : ℕ} {h1t_lt : g₁ / 8 < 8} {h2t_lt : g₂ / 8 < 8} {gt₁ gt₂ : CNOTGate G}
    (h1c : gt₁.ctrl = p1Equiv8 ⟨g₁ % 8, Nat.mod_lt _ (by decide)⟩)
    (h1t : gt₁.tgt = p1Equiv8 ⟨g₁ / 8, h1t_lt⟩)
    (h2c : gt₂.ctrl = p1Equiv8 ⟨g₂ % 8, Nat.mod_lt _ (by decide)⟩)
    (h2t : gt₂.tgt = p1Equiv8 ⟨g₂ / 8, h2t_lt⟩)
    (hg1 : g₁ ≠ 0) (hg2 : g₂ ≠ 0) (hd : disjGate6 g₁ g₂ = true) :
    gt₁.Disjoint gt₂ := by
  unfold disjGate6 at hd
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Nat.beq_eq, hg1, hg2, false_or] at hd
  rw [CNOTGate.disjoint_iff_support, Set.disjoint_left]
  intro v hv1 hv2
  rw [CNOTGate.support_eq] at hv1 hv2
  rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
  · exact hd.1.1.1 (congrArg Fin.val (p1Equiv8.injective (h1c.symm.trans (h.trans h2c))))
  · exact hd.1.1.2 (congrArg Fin.val (p1Equiv8.injective (h1c.symm.trans (h.trans h2t))))
  · exact hd.1.2 (congrArg Fin.val (p1Equiv8.injective (h1t.symm.trans (h.trans h2c))))
  · exact hd.2 (congrArg Fin.val (p1Equiv8.injective (h1t.symm.trans (h.trans h2t))))

private theorem disjGate6_symm {a b : ℕ} (h : disjGate6 a b = true) : disjGate6 b a = true := by
  unfold disjGate6 at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Nat.beq_eq] at h ⊢
  omega

private theorem pairwise_append4 {α : Type*} {R : α → α → Prop} {a b c d : List α}
    (ha : a.Pairwise R) (hb : b.Pairwise R) (hc : c.Pairwise R) (hd : d.Pairwise R)
    (hab : ∀ x ∈ a, ∀ y ∈ b, R x y) (hac : ∀ x ∈ a, ∀ y ∈ c, R x y)
    (had : ∀ x ∈ a, ∀ y ∈ d, R x y) (hbc : ∀ x ∈ b, ∀ y ∈ c, R x y)
    (hbd : ∀ x ∈ b, ∀ y ∈ d, R x y) (hcd : ∀ x ∈ c, ∀ y ∈ d, R x y) :
    (a ++ b ++ c ++ d).Pairwise R := by
  rw [List.pairwise_append, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨⟨ha, hb, hab⟩, hc, ?_⟩, hd, ?_⟩
  · intro x hx y hy
    rcases List.mem_append.mp hx with h1 | h2
    · exact hac x h1 y hy
    · exact hbc x h2 y hy
  · intro x hx y hy
    rcases List.mem_append.mp hx with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact had x h1 y hy
      · exact hbd x h2 y hy
    · exact hcd x h3 y hy

private theorem applyOpCode8_eq_seq (code : ℕ) (m : M8) :
    applyOpCode8 code m =
      applyGate8 (code / 262144) (applyGate8 ((code / 4096) % 64)
        (applyGate8 ((code / 64) % 64) (applyGate8 (code % 64) m))) := by
  have hc2 : code / 64 / 64 % 64 = (code / 4096) % 64 := by rw [Nat.div_div_eq_div_mul]
  have hc3 : code / 64 / 64 / 64 = code / 262144 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  unfold applyOpCode8
  simp only [p1ForceN_eq, p1ForceM8_eq]
  split_ifs with h0 h1 h2 h3
  · have h0' := Nat.eq_of_beq_eq_true h0
    have hq : code % 64 = 0 ∧ (code / 64) % 64 = 0 ∧ (code / 4096) % 64 = 0 ∧
        code / 262144 = 0 := by omega
    simp [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, applyGate8, p1ForceN_eq]
  · have h1' := Nat.eq_of_beq_eq_true h1
    have hq : (code / 64) % 64 = 0 ∧ (code / 4096) % 64 = 0 ∧ code / 262144 = 0 := by omega
    simp [hq.1, hq.2.1, hq.2.2, applyGate8, p1ForceN_eq]
  · have h2' := Nat.eq_of_beq_eq_true h2
    have hq : (code / 4096) % 64 = 0 ∧ code / 262144 = 0 := by omega
    simp [hq.1, hq.2, applyGate8, p1ForceN_eq]
  · have h3' := Nat.eq_of_beq_eq_true h3
    have hq : code / 262144 = 0 := by omega
    simp [hq, applyGate8, p1ForceN_eq, hc2]
  · simp only [hc2, hc3]

/-- Every valid 24-bit layer code realizes a depth-1 `CNOTLayer G` whose matrix action matches
`applyOpCode8`. -/
theorem buildLayer_of_validOpCode {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin 8, adj u.val v.val = true → G.Adj (p1Equiv8 u) (p1Equiv8 v))
    (code : ℕ) (hval : validOpCode adj code = true) :
    ∃ L : CNOTLayer G, ∀ (m : M8), m.Lt16 →
      (L.toMatrix * m.toMatrix.submatrix p1Equiv8.symm id).submatrix p1Equiv8 id =
        (applyOpCode8 code m).toMatrix := by
  unfold validOpCode at hval
  simp only [Bool.and_eq_true, Nat.ble_eq] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hv0⟩, hv1⟩, hv2⟩, hv3⟩, hd01⟩, hd02⟩, hd03⟩, hd12⟩, hd13⟩, hd23⟩
  let g0 := code % 64
  let g1 := (code / 64) % 64
  let g2 := (code / 4096) % 64
  let g3 := code / 262144
  have mkOpt : ∀ (g : ℕ), validGate6 adj g = true →
      ∃ xs : List (CNOTGate G),
        (g = 0 → xs = []) ∧
        (g ≠ 0 → ∃ gt : CNOTGate G, xs = [gt] ∧
          gt.ctrl = p1Equiv8 ⟨g % 8, Nat.mod_lt _ (by decide)⟩ ∧
          ∃ hlt : g / 8 < 8, gt.tgt = p1Equiv8 ⟨g / 8, hlt⟩) ∧
        ∀ m : M8, m.Lt16 →
          ((xs.map CNOTGate.toMatrix).prod * m.toMatrix.submatrix p1Equiv8.symm id).submatrix
            p1Equiv8 id = (applyGate8 g m).toMatrix := by
    intro g hv
    by_cases hg0 : g = 0
    · refine ⟨[], fun _ ↦ rfl, fun h ↦ absurd hg0 h, fun m _ ↦ ?_⟩
      subst hg0; ext i j; simp [applyGate8, p1ForceN_eq]
    · obtain ⟨gt, hc, ht, hact⟩ := applyGate8_toMatrix adj hadj g hv hg0
      refine ⟨[gt], fun h ↦ absurd h hg0, fun _ ↦ ⟨gt, rfl, hc, _, ht⟩, fun m hm ↦ ?_⟩
      simpa using hact m hm
  obtain ⟨xs0, h0z, h0nz, h0act⟩ := mkOpt g0 hv0
  obtain ⟨xs1, h1z, h1nz, h1act⟩ := mkOpt g1 hv1
  obtain ⟨xs2, h2z, h2nz, h2act⟩ := mkOpt g2 hv2
  obtain ⟨xs3, h3z, h3nz, h3act⟩ := mkOpt g3 hv3
  have hpair : ∀ (a b : ℕ) (xa xb : List (CNOTGate G)),
      (a = 0 → xa = []) →
      (a ≠ 0 → ∃ gt : CNOTGate G, xa = [gt] ∧
        gt.ctrl = p1Equiv8 ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ∧
        ∃ hlt : a / 8 < 8, gt.tgt = p1Equiv8 ⟨a / 8, hlt⟩) →
      (b = 0 → xb = []) →
      (b ≠ 0 → ∃ gt : CNOTGate G, xb = [gt] ∧
        gt.ctrl = p1Equiv8 ⟨b % 8, Nat.mod_lt _ (by decide)⟩ ∧
        ∃ hlt : b / 8 < 8, gt.tgt = p1Equiv8 ⟨b / 8, hlt⟩) →
      disjGate6 a b = true → ∀ x ∈ xa, ∀ y ∈ xb, x.Disjoint y := by
    intro a b xa xb haz hanz hbz hbnz hd x hx y hy
    by_cases ha : a = 0
    · rw [haz ha] at hx; cases hx
    · by_cases hb : b = 0
      · rw [hbz hb] at hy; cases hy
      · obtain ⟨gta, rfl, hac, _, hat⟩ := hanz ha
        obtain ⟨gtb, rfl, hbc, _, hbt⟩ := hbnz hb
        simp only [List.mem_singleton] at hx hy; subst hx; subst hy
        exact disj_of_disjGate6 hac hat hbc hbt ha hb hd
  have hsingle : ∀ (a : ℕ) (xa : List (CNOTGate G)),
      (a = 0 → xa = []) →
      (a ≠ 0 → ∃ gt : CNOTGate G, xa = [gt] ∧
        gt.ctrl = p1Equiv8 ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ∧
        ∃ hlt : a / 8 < 8, gt.tgt = p1Equiv8 ⟨a / 8, hlt⟩) →
      xa.Pairwise CNOTGate.Disjoint := by
    intro a xa haz hanz
    by_cases ha : a = 0
    · rw [haz ha]; exact List.Pairwise.nil
    · obtain ⟨gt, rfl, _⟩ := hanz ha; exact List.pairwise_singleton _ _
  let gs : List (CNOTGate G) := xs3 ++ xs2 ++ xs1 ++ xs0
  have hpd : gs.Pairwise CNOTGate.Disjoint :=
    pairwise_append4
      (hsingle g3 xs3 h3z h3nz) (hsingle g2 xs2 h2z h2nz)
      (hsingle g1 xs1 h1z h1nz) (hsingle g0 xs0 h0z h0nz)
      (hpair g3 g2 xs3 xs2 h3z h3nz h2z h2nz (disjGate6_symm hd23))
      (hpair g3 g1 xs3 xs1 h3z h3nz h1z h1nz (disjGate6_symm hd13))
      (hpair g3 g0 xs3 xs0 h3z h3nz h0z h0nz (disjGate6_symm hd03))
      (hpair g2 g1 xs2 xs1 h2z h2nz h1z h1nz (disjGate6_symm hd12))
      (hpair g2 g0 xs2 xs0 h2z h2nz h0z h0nz (disjGate6_symm hd02))
      (hpair g1 g0 xs1 xs0 h1z h1nz h0z h0nz (disjGate6_symm hd01))
  obtain ⟨L, hL⟩ := gateList_to_layer gs hpd
  refine ⟨L, fun m hm ↦ ?_⟩
  rw [applyOpCode8_eq_seq code m, hL]
  have hsub_inv : ∀ M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4) (ZMod 2),
      (M.submatrix p1Equiv8 id).submatrix p1Equiv8.symm id = M := fun M ↦ by ext i j; simp
  have hprod : (gs.map CNOTGate.toMatrix).prod =
      (xs3.map CNOTGate.toMatrix).prod *
      ((xs2.map CNOTGate.toMatrix).prod *
       ((xs1.map CNOTGate.toMatrix).prod * (xs0.map CNOTGate.toMatrix).prod)) := by
    dsimp [gs]
    rw [List.map_append, List.map_append, List.map_append,
        List.prod_append, List.prod_append, List.prod_append,
        Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hprod, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hm0 : (applyGate8 g0 m).Lt16 := applyGate8_lt16 g0 m hm
  have hm1 : (applyGate8 g1 (applyGate8 g0 m)).Lt16 := applyGate8_lt16 g1 _ hm0
  have hm2 : (applyGate8 g2 (applyGate8 g1 (applyGate8 g0 m))).Lt16 := applyGate8_lt16 g2 _ hm1
  have h0' : (xs0.map CNOTGate.toMatrix).prod * m.toMatrix.submatrix p1Equiv8.symm id =
      (applyGate8 g0 m).toMatrix.submatrix p1Equiv8.symm id := by
    rw [← h0act m hm, hsub_inv]
  rw [h0']
  have h1' : (xs1.map CNOTGate.toMatrix).prod *
        (applyGate8 g0 m).toMatrix.submatrix p1Equiv8.symm id =
      (applyGate8 g1 (applyGate8 g0 m)).toMatrix.submatrix p1Equiv8.symm id := by
    rw [← h1act _ hm0, hsub_inv]
  rw [h1']
  have h2' : (xs2.map CNOTGate.toMatrix).prod *
        (applyGate8 g1 (applyGate8 g0 m)).toMatrix.submatrix p1Equiv8.symm id =
      (applyGate8 g2 (applyGate8 g1 (applyGate8 g0 m))).toMatrix.submatrix p1Equiv8.symm id := by
    rw [← h2act _ hm1, hsub_inv]
  rw [h2']
  exact h3act _ hm2

/-- Any sequence of valid 24-bit layer codes that zeroes rows `4..7` of `m : M8` witnesses
`SolvesP1At G m.toMatrix cs.length`. -/
theorem solvesP1At_of_opCodeList {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin 8, adj u.val v.val = true → G.Adj (p1Equiv8 u) (p1Equiv8 v))
    (cs : List ℕ) (hcs : ∀ c ∈ cs, validOpCode adj c = true)
    (m : M8) (hm : m.Lt16)
    (hz : (cs.foldl (fun acc c ↦ applyOpCode8 c acc) m).botZero = true) :
    SolvesP1At G m.toMatrix cs.length := by
  induction cs generalizing m with
  | nil =>
    rw [List.foldl_nil] at hz
    rw [M8.botZero_iff m hm] at hz
    rw [solvesP1At_iff]
    refine ⟨CNOTCircuit.empty, by simp [CNOTCircuit.depth_empty], fun a j ↦ ?_⟩
    simpa [CNOTCircuit.toMatrix_empty] using hz a j
  | cons c tl ih =>
    simp only [List.foldl_cons] at hz
    have hc : validOpCode adj c = true := hcs c (List.mem_cons_self ..)
    have htl : ∀ c' ∈ tl, validOpCode adj c' = true := fun c' hc' ↦
      hcs c' (List.mem_cons_of_mem _ hc')
    obtain ⟨L, hL⟩ := buildLayer_of_validOpCode adj hadj c hc
    have hsol := ih htl (applyOpCode8 c m) (applyOpCode8_lt16 c m hm) hz
    have hpre := solvesP1At_of_circuit_pre (d₀ := 1) (CNOTCircuit.singleLayer L)
      (by simp [CNOTCircuit.depth_singleLayer])
      (by rw [CNOTCircuit.toMatrix_singleLayer, hL m hm]; exact hsol)
    exact solvesP1At_mono hpre (by simp; omega)

end Papers.arxiv_2303_07302

end
