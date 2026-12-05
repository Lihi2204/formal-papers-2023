module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00587.ColumnReduction

/-!
# Concrete Counterexamples for the Converse of the Main Theorem

This file establishes concrete counterexamples refuting the claimed converse direction of the main
presentation theorem and the adjacent-column direct-sum reduction in `arXiv:2307.00587`:

* For $\lambda = (2) \vdash 2$, whose conjugate $\lambda^* = (1, 1)$ has a repeated part of size
  $1$, every column has length at most $1$, so $G^{(2),\max}_k = G^{(2)}_k$ over any commutative
  ring $k$, and $M^{(2)}_k / G^{(2),\max}_k \cong S^{(2)}_k$ over any characteristic-zero field.
* For $\lambda = (3, 2) \vdash 5$, whose conjugate $\lambda^* = (2, 2, 1)$ has a repeated part
  $2 > 1$, the column-`0` maximal Garnir submodule is strictly smaller than the full column-`0`
  Garnir submodule over any nontrivial commutative ring $k$
  ($G^{(3,2),\max}_{k,0} \ne G^{(3,2)}_{k,0}$), refuting the direct-sum claim; nevertheless, the
  sum across columns satisfies $G^{(3,2),\max}_k = G^{(3,2)}_k$ and hence
  $M^{(3,2)}_k / G^{(3,2),\max}_k \cong S^{(3,2)}_k$ over any characteristic-zero field.

## Main declarations

* `Papers.arxiv_2307_00587.partitionTwo`, `Papers.arxiv_2307_00587.partitionThreeTwo`:
  the partitions $(2) \vdash 2$ and $(3, 2) \vdash 5$.
* `Papers.arxiv_2307_00587.garnirMaxSubmodule_eq_garnirSubmodule_partitionTwo`,
  `Papers.arxiv_2307_00587.garnirMaxQuotientModule_iso_spechtModule_partitionTwo`:
  maximal Garnir generation and Specht-module isomorphism for $\lambda = (2)$.
* `Papers.arxiv_2307_00587.garnirMaxColSubmodule_partitionThreeTwo_zero_ne_garnirColSubmodule`:
  strict inequality $G^{(3,2),\max}_{k,0} \ne G^{(3,2)}_{k,0}$ over any nontrivial commutative
  ring $k$.
* `Papers.arxiv_2307_00587.garnirMaxSubmodule_eq_garnirSubmodule_partitionThreeTwo`,
  `Papers.arxiv_2307_00587.garnirMaxQuotientModule_iso_spechtModule_partitionThreeTwo`:
  global maximal Garnir generation and Specht-module isomorphism for $\lambda = (3, 2)$ over any
  characteristic-zero field.
-/

public section

open CategoryTheory
open scoped BigOperators

namespace Papers.arxiv_2307_00587

/-! ## Counterexample $\lambda = (2)$ -/

/-- The partition $\lambda = (2) \vdash 2$, whose conjugate $\lambda^* = (1, 1)$ has a repeated
part. -/
def partitionTwo : (2 : ℕ).Partition where
  parts := {2}
  parts_pos hi := by simp at hi; omega
  parts_sum := by simp

/-- The parts multiset of `partitionTwo` is `{2}`. -/
@[simp] theorem partitionTwo_parts : partitionTwo.parts = {2} := by rfl

/-- The partition $\lambda = (3, 2) \vdash 5$, whose conjugate $\lambda^* = (2, 2, 1)$ has a
repeated part greater than $1$. -/
def partitionThreeTwo : (5 : ℕ).Partition where
  parts := {3, 2}
  parts_pos hi := by simp at hi; omega
  parts_sum := by decide

/-- The parts multiset of `partitionThreeTwo` is `{3, 2}`. -/
@[simp] theorem partitionThreeTwo_parts : partitionThreeTwo.parts = {3, 2} := by rfl

private theorem colLen_partitionTwo_one :
    (YoungDiagram.ofPartition partitionTwo).colLen 1 = 1 := by
  rw [YoungDiagram.colLen_ofPartition]
  decide

private theorem colLen_partitionTwo_add_two (c : ℕ) :
    (YoungDiagram.ofPartition partitionTwo).colLen (c + 2) = 0 := by
  rw [YoungDiagram.colLen_ofPartition]
  simp [partitionTwo]

/-- For $\lambda = (2)$, every column has length at most $1$, so maximal Garnir relations trivially
coincide with all Garnir relations over any commutative ring `k`. -/
theorem garnirMaxSubmodule_eq_garnirSubmodule_partitionTwo (k : Type*) [CommRing k] :
    SymmetricGroup.garnirMaxSubmodule k (YoungDiagram.ofPartition partitionTwo) =
      SymmetricGroup.garnirSubmodule k (YoungDiagram.ofPartition partitionTwo) := by
  rw [SymmetricGroup.garnirMaxSubmodule_def, SymmetricGroup.garnirSubmodule_def]
  congr 1
  funext c
  cases c with
  | zero =>
    refine le_antisymm (SymmetricGroup.garnirMaxColSubmodule_le_garnirColSubmodule k _ 0) ?_
    rw [SymmetricGroup.garnirColSubmodule_def, SymmetricGroup.garnirMaxColSubmodule_def,
      Submodule.span_le]
    rintro _ ⟨t, k', hk1, hk, rfl⟩
    rw [SetLike.mem_coe]
    have hk_eq : k' = (YoungDiagram.ofPartition partitionTwo).colLen 1 := by
      have h1 : (YoungDiagram.ofPartition partitionTwo).colLen (0 + 1) = 1 :=
        colLen_partitionTwo_one
      have h2 := colLen_partitionTwo_one
      omega
    subst hk_eq
    exact Submodule.subset_span ⟨t, hk1, rfl⟩
  | succ c =>
    rw [SymmetricGroup.garnirMaxColSubmodule_eq_bot_of_colLen_eq_zero k _ (c + 1)
        (colLen_partitionTwo_add_two c),
      SymmetricGroup.garnirColSubmodule_eq_bot_of_colLen_eq_zero k _ (c + 1)
        (colLen_partitionTwo_add_two c)]

/-- Counterexample $\lambda = (2)$: $M^{(2)}_k / G^{(2),\max}_k \cong S^{(2)}_k$ even though the
conjugate partition $(2)^* = (1, 1)$ does not have distinct parts. -/
theorem garnirMaxQuotientModule_iso_spechtModule_partitionTwo
    (k : Type*) [Field k] [CharZero k] :
    Nonempty (SymmetricGroup.garnirMaxQuotientModule k partitionTwo ≅
      TauCeti.spechtModule (R := k) partitionTwo) :=
  garnirMaxQuotientModule_iso_spechtModule_of_eq k partitionTwo
    (garnirMaxSubmodule_eq_garnirSubmodule_partitionTwo k)

/-! ## Counterexample $\lambda = (3, 2)$ -/

section PartitionThreeTwo

private abbrev D32 : YoungDiagram := YoungDiagram.ofPartition partitionThreeTwo

private theorem colLen_D32_zero : D32.colLen 0 = 2 := by
  rw [D32, YoungDiagram.colLen_ofPartition]; decide

private theorem colLen_D32_one : D32.colLen 1 = 2 := by
  rw [D32, YoungDiagram.colLen_ofPartition]; decide

private theorem colLen_D32_two : D32.colLen 2 = 1 := by
  rw [D32, YoungDiagram.colLen_ofPartition]; decide

private theorem colLen_D32_add_three (c : ℕ) : D32.colLen (c + 3) = 0 := by
  rw [D32, YoungDiagram.colLen_ofPartition]
  simp only [partitionThreeTwo, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a ha
  simp at ha
  omega

private theorem card_D32 : D32.card = 5 := YoungDiagram.card_ofPartition partitionThreeTwo

private def cell32 (i : Fin 5) : ↥D32.cells :=
  match i with
  | ⟨0, _⟩ => ⟨(0, 0), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_zero]; omega))⟩
  | ⟨1, _⟩ => ⟨(1, 0), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_zero]; omega))⟩
  | ⟨2, _⟩ => ⟨(0, 1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_one]; omega))⟩
  | ⟨3, _⟩ => ⟨(1, 1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_one]; omega))⟩
  | ⟨4, _⟩ => ⟨(0, 2), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_two]; omega))⟩

private def cell32Inv (x : ↥D32.cells) : Fin 5 :=
  match (x : ℕ × ℕ) with
  | (0, 0) => 0
  | (1, 0) => 1
  | (0, 1) => 2
  | (1, 1) => 3
  | _ => 4

private def tab0 : TauCeti.YoungTableau D32 :=
  ({ toFun := cell32Inv
     invFun := cell32
     left_inv := by
       rintro ⟨⟨r, c⟩, hx⟩
       have hlt : r < D32.colLen c :=
         YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hx)
       rcases c with _ | _ | _ | c
       · rw [colLen_D32_zero] at hlt
         interval_cases r <;> rfl
       · rw [colLen_D32_one] at hlt
         interval_cases r <;> rfl
       · rw [colLen_D32_two] at hlt
         interval_cases r
         rfl
       · rw [colLen_D32_add_three] at hlt
         omega
     right_inv := by intro i; fin_cases i <;> rfl } : ↥D32.cells ≃ Fin 5).trans
    (finCongr card_D32.symm)

private def e5 (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin D32.card) :=
  (finCongr card_D32.symm).permCongr σ

private theorem e5_mul (σ τ : Equiv.Perm (Fin 5)) : e5 (σ * τ) = e5 σ * e5 τ := by
  refine Equiv.ext fun x ↦ ?_
  simp [e5]

private theorem e5_one : e5 1 = 1 := by
  refine Equiv.ext fun x ↦ ?_
  simp [e5]

private theorem e5_swap (i j : Fin 5) :
    e5 (Equiv.swap i j) = Equiv.swap (finCongr card_D32.symm i) (finCongr card_D32.symm j) := by
  refine Equiv.ext fun x ↦ ?_
  simp only [e5, Equiv.permCongr_apply, Equiv.swap_apply_def, Equiv.symm_apply_eq]
  split_ifs <;> simp_all

private def p01 : Equiv.Perm (Fin 5) := Equiv.swap 0 1
private def p23 : Equiv.Perm (Fin 5) := Equiv.swap 2 3
private def p0213 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
private def p24 : Equiv.Perm (Fin 5) := Equiv.swap 2 4
private def p34 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
private def p02 : Equiv.Perm (Fin 5) := Equiv.swap 0 2
private def p12 : Equiv.Perm (Fin 5) := Equiv.swap 1 2

private def symPerm32 (s0 s1 s01 : Bool) : Equiv.Perm (Fin 5) :=
  (if s01 then p0213 else 1) * (if s0 then p01 else 1) * (if s1 then p23 else 1)

private noncomputable def permOf5 (a b c d e : Fin 5)
    (h : Function.Bijective ![a, b, c, d, e]) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective ![a, b, c, d, e] h

private theorem colExchange_tab0_02 :
    TauCeti.YoungTableau.colExchange tab0 0 (D32.colLen 1) le_rfl
      (Finset.univ : Finset (Fin (D32.colLen 0))) (by rw [Finset.card_univ, Fintype.card_fin,
        colLen_D32_zero, colLen_D32_one]) =
    TauCeti.YoungTableau.relabel (e5 p0213) tab0 := by
  refine Equiv.ext fun x ↦ ?_
  rcases x with ⟨⟨r, c⟩, hx⟩
  have hlt : r < D32.colLen c :=
    YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hx)
  have hcard : (Finset.univ : Finset (Fin (D32.colLen 0))).card = D32.colLen 1 := by
    rw [Finset.card_univ, Fintype.card_fin, colLen_D32_zero, colLen_D32_one]
  have hord : ∀ j : Fin (D32.colLen 1),
      ((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard j : ℕ) = (j : ℕ) := by
    intro j
    have huniq := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin (D32.colLen 0))))
      hcard (fun _ ↦ Finset.mem_univ _)
      (Fin.castOrderIso (colLen_D32_one.trans colLen_D32_zero.symm)).strictMono
    exact congrArg Fin.val (congrFun huniq j).symm
  rw [TauCeti.YoungTableau.colExchange_apply, TauCeti.YoungTableau.relabel_apply]
  rcases c with _ | _ | _ | c
  · rw [colLen_D32_zero] at hlt
    interval_cases r
    · have hj : (0 : ℕ) < D32.colLen 1 := by rw [colLen_D32_one]; omega
      have hcell : (⟨(0, 0), hx⟩ : ↥D32.cells) =
          ⟨(((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard ⟨0, hj⟩ : ℕ), 0),
            (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_colLen.mpr
                ((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard ⟨0, hj⟩).2)⟩ :=
        Subtype.ext (Prod.ext (hord ⟨0, hj⟩).symm rfl)
      rw [hcell, SymmetricGroup.colExchangeCellPerm_apply_orderEmb]
      apply Fin.ext
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
        hord ⟨0, hj⟩, cell32Inv, e5, Equiv.permCongr_apply, p0213]
      decide
    · have hj : (1 : ℕ) < D32.colLen 1 := by rw [colLen_D32_one]; omega
      have hcell : (⟨(1, 0), hx⟩ : ↥D32.cells) =
          ⟨(((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard ⟨1, hj⟩ : ℕ), 0),
            (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_colLen.mpr
                ((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard ⟨1, hj⟩).2)⟩ :=
        Subtype.ext (Prod.ext (hord ⟨1, hj⟩).symm rfl)
      rw [hcell, SymmetricGroup.colExchangeCellPerm_apply_orderEmb]
      apply Fin.ext
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
        hord ⟨1, hj⟩, cell32Inv, e5, Equiv.permCongr_apply, p0213]
      decide
  · rw [colLen_D32_one] at hlt
    interval_cases r
    · have hj : (0 : ℕ) < D32.colLen 1 := by rw [colLen_D32_one]; omega
      have hcell : (⟨(0, 1), hx⟩ : ↥D32.cells) =
          ⟨(((⟨0, hj⟩ : Fin (D32.colLen 1)) : ℕ), 0 + 1),
            (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hj)⟩ := rfl
      rw [hcell, SymmetricGroup.colExchangeCellPerm_apply_col_succ]
      apply Fin.ext
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
        hord ⟨0, hj⟩, cell32Inv, e5, Equiv.permCongr_apply, p0213]
      decide
    · have hj : (1 : ℕ) < D32.colLen 1 := by rw [colLen_D32_one]; omega
      have hcell : (⟨(1, 1), hx⟩ : ↥D32.cells) =
          ⟨(((⟨1, hj⟩ : Fin (D32.colLen 1)) : ℕ), 0 + 1),
            (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hj)⟩ := rfl
      rw [hcell, SymmetricGroup.colExchangeCellPerm_apply_col_succ]
      apply Fin.ext
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
        hord ⟨1, hj⟩, cell32Inv, e5, Equiv.permCongr_apply, p0213]
      decide
  · rw [colLen_D32_two] at hlt
    interval_cases r
    rw [SymmetricGroup.colExchangeCellPerm_apply_other]
    · apply Fin.ext
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
        cell32Inv, e5, Equiv.permCongr_apply, p0213]
      decide
    · intro h0; simp at h0
    · intro h1; simp at h1
  · rw [colLen_D32_add_three] at hlt
    omega

private theorem colExchange_singleton_eq_swap {μ : YoungDiagram} {c r0 : ℕ}
    (t : TauCeti.YoungTableau μ) (h1 : 1 ≤ μ.colLen (c + 1)) (hr0 : r0 < μ.colLen c) :
    TauCeti.YoungTableau.colExchange t c 1 h1 {⟨r0, hr0⟩} (Finset.card_singleton _) =
      TauCeti.YoungTableau.relabel
        (Equiv.swap
          (t ⟨(r0, c), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hr0)⟩)
          (t ⟨(0, c + 1), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))⟩))
        t := by
  let x0 : ↥μ.cells :=
    ⟨(r0, c), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hr0)⟩
  let y0 : ↥μ.cells :=
    ⟨(0, c + 1), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))⟩
  have hord : ({⟨r0, hr0⟩} : Finset (Fin (μ.colLen c))).orderEmbOfFin
      (Finset.card_singleton _) ⟨0, Nat.zero_lt_one⟩ = ⟨r0, hr0⟩ := by
    have hmem := Finset.orderEmbOfFin_mem ({⟨r0, hr0⟩} : Finset (Fin (μ.colLen c)))
      (Finset.card_singleton _) ⟨0, Nat.zero_lt_one⟩
    exact Finset.mem_singleton.mp hmem
  refine Equiv.ext fun z ↦ ?_
  rw [TauCeti.YoungTableau.colExchange_apply, TauCeti.YoungTableau.relabel_apply]
  by_cases hzx : z = x0
  · subst hzx
    have hx : x0 = ⟨((({⟨r0, hr0⟩} : Finset (Fin (μ.colLen c))).orderEmbOfFin
        (Finset.card_singleton _) ⟨0, Nat.zero_lt_one⟩ : ℕ), c),
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr
          (({⟨r0, hr0⟩} : Finset (Fin (μ.colLen c))).orderEmbOfFin
            (Finset.card_singleton _) ⟨0, Nat.zero_lt_one⟩).2)⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · exact (congrArg Fin.val hord).symm
      · rfl
    rw [hx, SymmetricGroup.colExchangeCellPerm_apply_orderEmb, ← hx, Equiv.swap_apply_left]
  · by_cases hzy : z = y0
    · subst hzy
      have hy : y0 = ⟨(((⟨0, Nat.zero_lt_one⟩ : Fin 1) : ℕ), c + 1),
          (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))⟩ := rfl
      rw [hy, SymmetricGroup.colExchangeCellPerm_apply_col_succ, ← hy, Equiv.swap_apply_right]
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Fin.val hord
      · rfl
    · rw [SymmetricGroup.colExchangeCellPerm_apply_other]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hzx (t.injective h))
          (fun h ↦ hzy (t.injective h))]
      · intro hc hr' hmem
        have hr_eq : (z : ℕ × ℕ).1 = r0 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
        exact hzx (Subtype.ext (Prod.ext hr_eq hc))
      · intro hc
        by_contra hlt
        have hr0' : (z : ℕ × ℕ).1 = 0 := by omega
        exact hzy (Subtype.ext (Prod.ext hr0' hc))

private theorem sum_card_one_fin2 {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m = 2)
    (f : {I : Finset (Fin m) // I.card = 1} → M) :
    ∑ I : {I : Finset (Fin m) // I.card = 1}, f I =
      f ⟨{⟨0, by omega⟩}, Finset.card_singleton _⟩ +
        f ⟨{⟨1, by omega⟩}, Finset.card_singleton _⟩ := by
  let a0 : {I : Finset (Fin m) // I.card = 1} := ⟨{⟨0, by omega⟩}, Finset.card_singleton _⟩
  let a1 : {I : Finset (Fin m) // I.card = 1} := ⟨{⟨1, by omega⟩}, Finset.card_singleton _⟩
  have hne : a0 ≠ a1 := by
    intro h
    have hmem : (⟨0, by omega⟩ : Fin m) ∈ ({⟨1, by omega⟩} : Finset (Fin m)) := by
      have h1 : ({⟨0, by omega⟩} : Finset (Fin m)) = {⟨1, by omega⟩} := congrArg Subtype.val h
      rw [← h1]
      exact Finset.mem_singleton_self _
    have h01 := Finset.mem_singleton.mp hmem
    have hval := congrArg Fin.val h01
    simp at hval
  have huniv : (Finset.univ : Finset {I : Finset (Fin m) // I.card = 1}) = {a0, a1} := by
    ext ⟨I, hI⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hI
    have hx : (x : ℕ) < 2 := by omega
    interval_cases hxval : (x : ℕ)
    · left; congr 1; exact Fin.ext hxval
    · right; congr 1; exact Fin.ext hxval
  rw [huniv, Finset.sum_pair hne]

private theorem isColumnStrict_D32_of_cols (t : TauCeti.YoungTableau D32)
    (h0 : ∀ (h00 : (0, 0) ∈ D32.cells) (h10 : (1, 0) ∈ D32.cells),
      t ⟨(0, 0), h00⟩ < t ⟨(1, 0), h10⟩)
    (h1 : ∀ (h01 : (0, 1) ∈ D32.cells) (h11 : (1, 1) ∈ D32.cells),
      t ⟨(0, 1), h01⟩ < t ⟨(1, 1), h11⟩) :
    t.IsColumnStrict := by
  rw [TauCeti.YoungTableau.isColumnStrict_iff]
  rintro ⟨⟨r1, c1⟩, hx1⟩ ⟨⟨r2, c2⟩, hx2⟩ hc hr
  dsimp only at hc hr
  subst hc
  have hr1 : r1 < D32.colLen c1 :=
    YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hx1)
  have hr2 : r2 < D32.colLen c1 :=
    YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hx2)
  rcases c1 with _ | _ | _ | c
  · rw [colLen_D32_zero] at hr1 hr2
    have h10 : r1 = 0 := by omega
    have h21 : r2 = 1 := by omega
    subst h10; subst h21
    exact h0 hx1 hx2
  · rw [colLen_D32_one] at hr1 hr2
    have h10 : r1 = 0 := by omega
    have h21 : r2 = 1 := by omega
    subst h10; subst h21
    exact h1 hx1 hx2
  · rw [colLen_D32_two] at hr1 hr2; omega
  · rw [colLen_D32_add_three] at hr1; omega

private theorem isColumnStrict_tab0 : tab0.IsColumnStrict :=
  isColumnStrict_D32_of_cols tab0
    (fun _ _ ↦ by
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, cell32Inv, Fin.lt_def, finCongr_apply,
        Fin.val_cast]
      decide)
    (fun _ _ ↦ by
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, cell32Inv, Fin.lt_def, finCongr_apply,
        Fin.val_cast]
      decide)

private theorem isColumnStrict_relabel_p12 :
    (TauCeti.YoungTableau.relabel (e5 p12) tab0).IsColumnStrict :=
  isColumnStrict_D32_of_cols (TauCeti.YoungTableau.relabel (e5 p12) tab0)
    (fun _ _ ↦ by
      rw [TauCeti.YoungTableau.relabel_apply, TauCeti.YoungTableau.relabel_apply]
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, cell32Inv, e5, Equiv.permCongr_apply,
        p12, Fin.lt_def, finCongr_apply, Fin.val_cast]
      decide)
    (fun _ _ ↦ by
      rw [TauCeti.YoungTableau.relabel_apply, TauCeti.YoungTableau.relabel_apply]
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, cell32Inv, e5, Equiv.permCongr_apply,
        p12, Fin.lt_def, finCongr_apply, Fin.val_cast]
      decide)

private theorem isColumnStrict_relabel_p12_p02 :
    (TauCeti.YoungTableau.relabel (e5 (p12 * p02)) tab0).IsColumnStrict :=
  isColumnStrict_D32_of_cols (TauCeti.YoungTableau.relabel (e5 (p12 * p02)) tab0)
    (fun _ _ ↦ by
      rw [TauCeti.YoungTableau.relabel_apply, TauCeti.YoungTableau.relabel_apply]
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, cell32Inv, e5, Equiv.permCongr_apply,
        Equiv.Perm.mul_apply, p12, p02, Fin.lt_def, finCongr_apply, Fin.val_cast]
      decide)
    (fun _ _ ↦ by
      rw [TauCeti.YoungTableau.relabel_apply, TauCeti.YoungTableau.relabel_apply]
      simp only [tab0, Equiv.trans_apply, Equiv.coe_fn_mk, cell32Inv, e5, Equiv.permCongr_apply,
        Equiv.Perm.mul_apply, p12, p02, Fin.lt_def, finCongr_apply, Fin.val_cast]
      decide)

private theorem colExchange_D32_02_isColumnStrict {t : TauCeti.YoungTableau D32}
    (ht : t.IsColumnStrict) :
    (TauCeti.YoungTableau.colExchange t 0 (D32.colLen 1) le_rfl
      (Finset.univ : Finset (Fin (D32.colLen 0)))
      (by rw [Finset.card_univ, Fintype.card_fin, colLen_D32_zero,
        colLen_D32_one])).IsColumnStrict := by
  have hcard : (Finset.univ : Finset (Fin (D32.colLen 0))).card = D32.colLen 1 := by
    rw [Finset.card_univ, Fintype.card_fin, colLen_D32_zero, colLen_D32_one]
  have hord : ∀ j : Fin (D32.colLen 1),
      ((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard j : ℕ) = (j : ℕ) := by
    intro j
    have huniq := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin (D32.colLen 0))))
      hcard (fun _ ↦ Finset.mem_univ _)
      (Fin.castOrderIso (colLen_D32_one.trans colLen_D32_zero.symm)).strictMono
    exact congrArg Fin.val (congrFun huniq j).symm
  rw [TauCeti.YoungTableau.isColumnStrict_iff] at ht
  refine isColumnStrict_D32_of_cols _ (fun hx1 hx2 ↦ ?_) (fun hx1 hx2 ↦ ?_)
  · rw [TauCeti.YoungTableau.colExchange_apply, TauCeti.YoungTableau.colExchange_apply]
    have hr1 : 0 < D32.colLen 1 := by rw [colLen_D32_one]; omega
    have hr2 : 1 < D32.colLen 1 := by rw [colLen_D32_one]; omega
    have hc1 : (⟨(0, 0), hx1⟩ : ↥D32.cells) =
        ⟨(((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard ⟨0, hr1⟩ : ℕ), 0),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr
            ((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard ⟨0, hr1⟩).2)⟩ :=
      Subtype.ext (Prod.ext (hord ⟨0, hr1⟩).symm rfl)
    have hc2 : (⟨(1, 0), hx2⟩ : ↥D32.cells) =
        ⟨(((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard ⟨1, hr2⟩ : ℕ), 0),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr
            ((Finset.univ : Finset (Fin (D32.colLen 0))).orderEmbOfFin hcard ⟨1, hr2⟩).2)⟩ :=
      Subtype.ext (Prod.ext (hord ⟨1, hr2⟩).symm rfl)
    rw [hc1, hc2, SymmetricGroup.colExchangeCellPerm_apply_orderEmb,
      SymmetricGroup.colExchangeCellPerm_apply_orderEmb]
    exact ht _ _ rfl (by simp)
  · have hr1 : 0 < D32.colLen 1 := by rw [colLen_D32_one]; omega
    have hr2 : 1 < D32.colLen 1 := by rw [colLen_D32_one]; omega
    rw [TauCeti.YoungTableau.colExchange_apply, TauCeti.YoungTableau.colExchange_apply]
    have hc1 : (⟨(0, 1), hx1⟩ : ↥D32.cells) =
        ⟨(((⟨0, hr1⟩ : Fin (D32.colLen 1)) : ℕ), 0 + 1),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hr1)⟩ := rfl
    have hc2 : (⟨(1, 1), hx2⟩ : ↥D32.cells) =
        ⟨(((⟨1, hr2⟩ : Fin (D32.colLen 1)) : ℕ), 0 + 1),
          (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hr2)⟩ := rfl
    rw [hc1, hc2, SymmetricGroup.colExchangeCellPerm_apply_col_succ,
      SymmetricGroup.colExchangeCellPerm_apply_col_succ]
    exact ht _ _ rfl (by simp [hord])

private theorem fultonGarnir_tab0_01_mem (k : Type*) [Field k] [CharZero k] :
    TauCeti.YoungTableau.fultonGarnir k tab0 0 1 (by rw [colLen_D32_one]; omega) ∈
      SymmetricGroup.garnirMaxSubmodule k D32 := by
  let Q := SymmetricGroup.columnTabloidSpace k D32 ⧸ SymmetricGroup.garnirMaxSubmodule k D32
  let q : SymmetricGroup.columnTabloidSpace k D32 →ₗ[k] Q :=
    Submodule.mkQ (SymmetricGroup.garnirMaxSubmodule k D32)
  let v : Equiv.Perm (Fin 5) → Q :=
    fun σ ↦ q (SymmetricGroup.columnTabloid k (TauCeti.YoungTableau.relabel (e5 σ) tab0))
  have hq_zero : ∀ {w : SymmetricGroup.columnTabloidSpace k D32},
      w ∈ SymmetricGroup.garnirMaxSubmodule k D32 → q w = 0 :=
    fun hw ↦ (Submodule.Quotient.mk_eq_zero _).mpr hw
  have hv_swap0 : ∀ σ : Equiv.Perm (Fin 5), v (σ * p01) = - v σ := by
    intro σ
    dsimp only [v]
    rw [e5_mul, p01, e5_swap]
    have hconj : e5 σ * Equiv.swap (finCongr card_D32.symm 0) (finCongr card_D32.symm 1) =
        Equiv.swap (e5 σ (finCongr card_D32.symm 0)) (e5 σ (finCongr card_D32.symm 1)) * e5 σ := by
      refine Equiv.ext fun x ↦ ?_
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [hconj, ← TauCeti.YoungTableau.relabel_relabel]
    have hne : e5 σ (finCongr card_D32.symm 0) ≠ e5 σ (finCongr card_D32.symm 1) := by
      intro h; exact absurd ((finCongr card_D32.symm).injective ((e5 σ).injective h)) (by decide)
    have hcol : TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel (e5 σ) tab0)
          (e5 σ (finCongr card_D32.symm 0)) =
        TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel (e5 σ) tab0)
          (e5 σ (finCongr card_D32.symm 1)) := by
      rw [TauCeti.YoungTableau.colIndex_relabel, TauCeti.YoungTableau.colIndex_relabel,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def]
      simp [tab0, cell32]
    rw [SymmetricGroup.columnTabloid_relabel_swap_of_colIndex_eq k hne hcol, map_neg]
  have hv_swap1 : ∀ σ : Equiv.Perm (Fin 5), v (σ * p23) = - v σ := by
    intro σ
    dsimp only [v]
    rw [e5_mul, p23, e5_swap]
    have hconj : e5 σ * Equiv.swap (finCongr card_D32.symm 2) (finCongr card_D32.symm 3) =
        Equiv.swap (e5 σ (finCongr card_D32.symm 2)) (e5 σ (finCongr card_D32.symm 3)) * e5 σ := by
      refine Equiv.ext fun x ↦ ?_
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [hconj, ← TauCeti.YoungTableau.relabel_relabel]
    have hne : e5 σ (finCongr card_D32.symm 2) ≠ e5 σ (finCongr card_D32.symm 3) := by
      intro h; exact absurd ((finCongr card_D32.symm).injective ((e5 σ).injective h)) (by decide)
    have hcol : TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel (e5 σ) tab0)
          (e5 σ (finCongr card_D32.symm 2)) =
        TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel (e5 σ) tab0)
          (e5 σ (finCongr card_D32.symm 3)) := by
      rw [TauCeti.YoungTableau.colIndex_relabel, TauCeti.YoungTableau.colIndex_relabel,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def]
      simp [tab0, cell32]
    rw [SymmetricGroup.columnTabloid_relabel_swap_of_colIndex_eq k hne hcol, map_neg]
  have hv_swap01 : ∀ σ : Equiv.Perm (Fin 5), v (σ * p0213) = v σ := by
    intro σ
    have hmem : TauCeti.YoungTableau.fultonGarnir k (TauCeti.YoungTableau.relabel (e5 σ) tab0)
        0 (D32.colLen 1) le_rfl ∈ SymmetricGroup.garnirMaxSubmodule k D32 := by
      rw [SymmetricGroup.garnirMaxSubmodule_def]
      refine le_iSup (SymmetricGroup.garnirMaxColSubmodule k D32) 0 ?_
      rw [SymmetricGroup.garnirMaxColSubmodule_def]
      exact Submodule.subset_span ⟨_, by rw [colLen_D32_one]; omega, rfl⟩
    have hz := hq_zero hmem
    rw [← SymmetricGroup.columnTabloidRep_fultonGarnir, TauCeti.YoungTableau.fultonGarnir_def] at hz
    have hcard : (Finset.univ : Finset (Fin (D32.colLen 0))).card = D32.colLen 1 := by
      rw [Finset.card_univ, Fintype.card_fin, colLen_D32_zero, colLen_D32_one]
    have hsub : (Finset.univ : Finset {I : Finset (Fin (D32.colLen 0)) //
        I.card = D32.colLen 1}) = {⟨Finset.univ, hcard⟩} := by
      ext ⟨I, hI⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff]
      exact Finset.eq_univ_of_card I (by rw [hI, Fintype.card_fin, colLen_D32_one, colLen_D32_zero])
    rw [hsub, Finset.sum_singleton, colExchange_tab0_02, map_sub,
      SymmetricGroup.columnTabloidRep_apply_columnTabloid,
      SymmetricGroup.columnTabloidRep_apply_columnTabloid,
      TauCeti.YoungTableau.relabel_relabel, ← e5_mul, map_sub, sub_eq_zero] at hz
    exact hz.symm
  have hv_sym : ∀ (τ : Equiv.Perm (Fin 5)) (s0 s1 s01 : Bool),
      v (τ * symPerm32 s0 s1 s01) = if xor s0 s1 then - v τ else v τ := by
    intro τ s0 s1 s01
    cases s0 <;> cases s1 <;> cases s01 <;>
      simp [symPerm32, ← mul_assoc, hv_swap0, hv_swap1, hv_swap01]
  have hv_jac : ∀ σ : Equiv.Perm (Fin 5), v σ - v (σ * p24) - v (σ * p34) = 0 := by
    intro σ
    have hmem : TauCeti.YoungTableau.fultonGarnir k (TauCeti.YoungTableau.relabel (e5 σ) tab0)
        1 (D32.colLen 2) le_rfl ∈ SymmetricGroup.garnirMaxSubmodule k D32 := by
      rw [SymmetricGroup.garnirMaxSubmodule_def]
      refine le_iSup (SymmetricGroup.garnirMaxColSubmodule k D32) 1 ?_
      rw [SymmetricGroup.garnirMaxColSubmodule_def]
      exact Submodule.subset_span ⟨_, by rw [colLen_D32_two], rfl⟩
    have hmem1 : TauCeti.YoungTableau.fultonGarnir k (TauCeti.YoungTableau.relabel (e5 σ) tab0)
        1 1 (by rw [colLen_D32_two]) ∈ SymmetricGroup.garnirMaxSubmodule k D32 := by
      have hcast : TauCeti.YoungTableau.fultonGarnir k (TauCeti.YoungTableau.relabel (e5 σ) tab0)
          1 1 (by rw [colLen_D32_two]) =
        TauCeti.YoungTableau.fultonGarnir k (TauCeti.YoungTableau.relabel (e5 σ) tab0)
          1 (D32.colLen 2) le_rfl := by
        congr 1; exact colLen_D32_two.symm
      rwa [hcast]
    have hz := hq_zero hmem1
    rw [← SymmetricGroup.columnTabloidRep_fultonGarnir, TauCeti.YoungTableau.fultonGarnir_def,
      sum_card_one_fin2 colLen_D32_one, colExchange_singleton_eq_swap,
      colExchange_singleton_eq_swap] at hz
    have h0 : tab0 ⟨(0, 1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_one]; omega))⟩ =
        finCongr card_D32.symm 2 := rfl
    have h1 : tab0 ⟨(1, 1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_one]; omega))⟩ =
        finCongr card_D32.symm 3 := rfl
    have h2 : tab0 ⟨(0, 2), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_two]; omega))⟩ =
        finCongr card_D32.symm 4 := rfl
    simp only [h0, h1, h2, ← e5_swap, map_sub, map_add,
      SymmetricGroup.columnTabloidRep_apply_columnTabloid,
      TauCeti.YoungTableau.relabel_relabel, ← e5_mul] at hz
    change v σ - (v (σ * p24) + v (σ * p34)) = 0 at hz
    rw [← sub_sub] at hz
    exact hz
  have hnorm : ∀ (σ τ : Equiv.Perm (Fin 5)) (s0 s1 s01 : Bool),
      (∀ i : Fin 5, σ i = (τ * symPerm32 s0 s1 s01) i) →
      v σ = if xor s0 s1 then - v τ else v τ := by
    intro σ τ s0 s1 s01 h
    rw [show σ = τ * symPerm32 s0 s1 s01 from Equiv.ext h, hv_sym]
  -- Define the 15 canonical basis permutations of Fin 5
  let w01234 := permOf5 0 1 2 3 4 (by decide)
  let w01243 := permOf5 0 1 2 4 3 (by decide)
  let w01342 := permOf5 0 1 3 4 2 (by decide)
  let w02134 := permOf5 0 2 1 3 4 (by decide)
  let w02143 := permOf5 0 2 1 4 3 (by decide)
  let w02341 := permOf5 0 2 3 4 1 (by decide)
  let w03124 := permOf5 0 3 1 2 4 (by decide)
  let w03142 := permOf5 0 3 1 4 2 (by decide)
  let w03241 := permOf5 0 3 2 4 1 (by decide)
  let w04123 := permOf5 0 4 1 2 3 (by decide)
  let w04132 := permOf5 0 4 1 3 2 (by decide)
  let w04231 := permOf5 0 4 2 3 1 (by decide)
  let w12340 := permOf5 1 2 3 4 0 (by decide)
  let w13240 := permOf5 1 3 2 4 0 (by decide)
  let w14230 := permOf5 1 4 2 3 0 (by decide)
  -- The 10 Jacobi equations normalized to the 15 canonical vectors
  have hj1 : v w01234 + v w01342 - v w01243 = 0 := by
    let σ := permOf5 0 1 2 3 4 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w01234 false false false (by decide),
      hnorm (σ * p24) w01342 false true false (by decide),
      hnorm (σ * p34) w01243 false false false (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj2 : v w02134 + v w02341 - v w02143 = 0 := by
    let σ := permOf5 0 2 1 3 4 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w02134 false false false (by decide),
      hnorm (σ * p24) w02341 false true false (by decide),
      hnorm (σ * p34) w02143 false false false (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj3 : v w03124 + v w03241 - v w03142 = 0 := by
    let σ := permOf5 0 3 1 2 4 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w03124 false false false (by decide),
      hnorm (σ * p24) w03241 false true false (by decide),
      hnorm (σ * p34) w03142 false false false (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj4 : v w04123 + v w04231 - v w04132 = 0 := by
    let σ := permOf5 0 4 1 2 3 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w04123 false false false (by decide),
      hnorm (σ * p24) w04231 false true false (by decide),
      hnorm (σ * p34) w04132 false false false (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj5 : v w03124 + v w12340 - v w04123 = 0 := by
    let σ := permOf5 1 2 0 3 4 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w03124 false false true (by decide),
      hnorm (σ * p24) w12340 false true false (by decide),
      hnorm (σ * p34) w04123 false false true (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj6 : v w02134 + v w13240 - v w04132 = 0 := by
    let σ := permOf5 1 3 0 2 4 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w02134 false false true (by decide),
      hnorm (σ * p24) w13240 false true false (by decide),
      hnorm (σ * p34) w04132 false false true (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj7 : v w02143 + v w14230 - v w03142 = 0 := by
    let σ := permOf5 1 4 0 2 3 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w02143 false false true (by decide),
      hnorm (σ * p24) w14230 false true false (by decide),
      hnorm (σ * p34) w03142 false false true (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj8 : v w01234 + v w14230 - v w04231 = 0 := by
    let σ := permOf5 2 3 0 1 4 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w01234 false false true (by decide),
      hnorm (σ * p24) w14230 false true true (by decide),
      hnorm (σ * p34) w04231 false false true (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj9 : v w01243 + v w13240 - v w03241 = 0 := by
    let σ := permOf5 2 4 0 1 3 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w01243 false false true (by decide),
      hnorm (σ * p24) w13240 false true true (by decide),
      hnorm (σ * p34) w03241 false false true (by decide)] at h
    simpa [sub_neg_eq_add] using h
  have hj10 : v w01342 + v w12340 - v w02341 = 0 := by
    let σ := permOf5 3 4 0 1 2 (by decide)
    have h := hv_jac σ
    rw [hnorm σ w01342 false false true (by decide),
      hnorm (σ * p24) w12340 false true true (by decide),
      hnorm (σ * p34) w02341 false false true (by decide)] at h
    simpa [sub_neg_eq_add] using h
  -- Combine the 10 equations to obtain 2 • (v w01234 - v w02134 + v w03124) = 0
  have h2zero : (2 : k) • (v w01234 - v w02134 + v w03124) = 0 := by
    have hcomb :
        (v w01234 + v w01342 - v w01243) - (v w02134 + v w02341 - v w02143) +
        (v w03124 + v w03241 - v w03142) + (v w04123 + v w04231 - v w04132) +
        (v w03124 + v w12340 - v w04123) - (v w02134 + v w13240 - v w04132) -
        (v w02143 + v w14230 - v w03142) + (v w01234 + v w14230 - v w04231) +
        (v w01243 + v w13240 - v w03241) - (v w01342 + v w12340 - v w02341) = 0 := by
      rw [hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, hj10]
      abel
    have hlin : (2 : k) • (v w01234 - v w02134 + v w03124) =
        (v w01234 + v w01342 - v w01243) - (v w02134 + v w02341 - v w02143) +
        (v w03124 + v w03241 - v w03142) + (v w04123 + v w04231 - v w04132) +
        (v w03124 + v w12340 - v w04123) - (v w02134 + v w13240 - v w04132) -
        (v w02143 + v w14230 - v w03142) + (v w01234 + v w14230 - v w04231) +
        (v w01243 + v w13240 - v w03241) - (v w01342 + v w12340 - v w02341) := by
      rw [two_smul]
      abel
    rw [hlin, hcomb]
  have hzero : v w01234 - v w02134 + v w03124 = 0 :=
    (smul_eq_zero.mp h2zero).resolve_left (by norm_num : (2 : k) ≠ 0)
  -- Identify q (fultonGarnir k tab0 0 1 _) with v w01234 - v w02134 + v w03124
  have hfg : q (TauCeti.YoungTableau.fultonGarnir k tab0 0 1 (by rw [colLen_D32_one]; omega)) =
      0 := by
    rw [TauCeti.YoungTableau.fultonGarnir_def, sum_card_one_fin2 colLen_D32_zero,
      colExchange_singleton_eq_swap, colExchange_singleton_eq_swap]
    have h0 : tab0 ⟨(0, 0), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_zero]; omega))⟩ =
        finCongr card_D32.symm 0 := rfl
    have h1 : tab0 ⟨(1, 0), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_zero]; omega))⟩ =
        finCongr card_D32.symm 1 := rfl
    have h2 : tab0 ⟨(0, 1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_one]; omega))⟩ =
        finCongr card_D32.symm 2 := rfl
    simp only [h0, h1, h2, ← e5_swap, map_sub, map_add]
    have htab0 : q (SymmetricGroup.columnTabloid k tab0) = v 1 := by
      dsimp only [v]; rw [e5_one, TauCeti.YoungTableau.relabel_one]
    rw [htab0]
    change v 1 - (v p02 + v p12) = 0
    rw [hnorm 1 w01234 false false false (by decide),
      hnorm p02 w03124 true false true (by decide),
      hnorm p12 w02134 false false false (by decide)]
    simpa [sub_neg_eq_add] using by
      rw [← hzero]; abel
  exact (Submodule.Quotient.mk_eq_zero _).mp hfg

end PartitionThreeTwo

/-- For $\lambda = (3, 2)$, over any nontrivial commutative ring `k`, the column-`0` maximal Garnir
submodule is strictly smaller than the full column-`0` Garnir submodule. This directly refutes the
adjacent-column direct-sum reduction claimed in the paper. -/
theorem garnirMaxColSubmodule_partitionThreeTwo_zero_ne_garnirColSubmodule
    (k : Type*) [CommRing k] [Nontrivial k] :
    SymmetricGroup.garnirMaxColSubmodule k (YoungDiagram.ofPartition partitionThreeTwo) 0 ≠
      SymmetricGroup.garnirColSubmodule k (YoungDiagram.ofPartition partitionThreeTwo) 0 := by
  let L : SymmetricGroup.columnTabloidSpace k D32 →ₗ[k] k :=
    (SymmetricGroup.columnTabloidBasis k D32).constr k (fun _ ↦ (1 : k))
  have hL_strict : ∀ {t : TauCeti.YoungTableau D32}, t.IsColumnStrict →
      L (SymmetricGroup.columnTabloid k t) = 1 := by
    intro t ht
    rw [← SymmetricGroup.columnTabloidBasis_apply k (s := ⟨t, ht⟩)]
    exact Module.Basis.constr_basis _ _ _ _
  have hL_max : ∀ w ∈ SymmetricGroup.garnirMaxColSubmodule k D32 0, L w = 0 := by
    intro w hw
    rw [SymmetricGroup.garnirMaxColSubmodule_def] at hw
    refine Submodule.span_induction ?_ (map_zero L)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [map_smul, hx, smul_zero]) hw
    rintro _ ⟨t, _, rfl⟩
    have ht_eq := SymmetricGroup.columnTabloid_eq_sign_smul_sortCol k t
    have hβ := TauCeti.YoungTableau.colSortPerm_mem_colSubgroup t
    let β := TauCeti.YoungTableau.colSortPerm t
    have hcard : (Finset.univ : Finset (Fin (D32.colLen 0))).card = D32.colLen 1 := by
      rw [Finset.card_univ, Fintype.card_fin, colLen_D32_zero, colLen_D32_one]
    have hsub : (Finset.univ : Finset {I : Finset (Fin (D32.colLen 0)) //
        I.card = D32.colLen 1}) = {⟨Finset.univ, hcard⟩} := by
      ext ⟨I, hI⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff]
      exact Finset.eq_univ_of_card I (by rw [hI, Fintype.card_fin, colLen_D32_one, colLen_D32_zero])
    have hfg : TauCeti.YoungTableau.fultonGarnir k t 0 (D32.colLen 1) le_rfl =
        ((Equiv.Perm.sign β : ℤ) : k) •
          TauCeti.YoungTableau.fultonGarnir k (TauCeti.YoungTableau.sortCol t) 0
            (D32.colLen 1) le_rfl := by
      have hrel := TauCeti.YoungTableau.fultonGarnir_max_relabel_of_mem_colSubgroup k t 0 hβ
      rw [TauCeti.YoungTableau.relabel_colSortPerm] at hrel
      have hmul : ((Equiv.Perm.sign β : ℤ) : k) * ((Equiv.Perm.sign β : ℤ) : k) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign β) with h | h <;> simp [h]
      rw [hrel, smul_smul, hmul, one_smul]
    rw [hfg, map_smul, TauCeti.YoungTableau.fultonGarnir_def, hsub, Finset.sum_singleton, map_sub,
      hL_strict (TauCeti.YoungTableau.sortCol_isColumnStrict t),
      hL_strict (colExchange_D32_02_isColumnStrict (TauCeti.YoungTableau.sortCol_isColumnStrict t)),
      sub_self, smul_zero]
  have hL_g01 :
      L (TauCeti.YoungTableau.fultonGarnir k tab0 0 1 (by rw [colLen_D32_one]; omega)) = 1 := by
    rw [TauCeti.YoungTableau.fultonGarnir_def, sum_card_one_fin2 colLen_D32_zero,
      colExchange_singleton_eq_swap, colExchange_singleton_eq_swap]
    have h0 : tab0 ⟨(0, 0), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_zero]; omega))⟩ =
        finCongr card_D32.symm 0 := rfl
    have h1 : tab0 ⟨(1, 0), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_zero]; omega))⟩ =
        finCongr card_D32.symm 1 := rfl
    have h2 : tab0 ⟨(0, 1), (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_D32_one]; omega))⟩ =
        finCongr card_D32.symm 2 := rfl
    simp only [h0, h1, h2, ← e5_swap, map_sub, map_add]
    have hL0 : L (SymmetricGroup.columnTabloid k tab0) = 1 := hL_strict isColumnStrict_tab0
    have hL2 : L (SymmetricGroup.columnTabloid k (TauCeti.YoungTableau.relabel (e5 p12) tab0)) =
        1 :=
      hL_strict isColumnStrict_relabel_p12
    have hL1 : L (SymmetricGroup.columnTabloid k (TauCeti.YoungTableau.relabel (e5 p02) tab0)) =
        -1 := by
      have hne : finCongr card_D32.symm (1 : Fin 5) ≠ finCongr card_D32.symm (2 : Fin 5) := by
        intro h; exact absurd ((finCongr card_D32.symm).injective h) (by decide)
      have hcol : TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel (e5 p02) tab0)
            (finCongr card_D32.symm 1) =
          TauCeti.YoungTableau.colIndex (TauCeti.YoungTableau.relabel (e5 p02) tab0)
            (finCongr card_D32.symm 2) := by
        rw [TauCeti.YoungTableau.colIndex_relabel, TauCeti.YoungTableau.colIndex_relabel]
        have h1' : (e5 p02)⁻¹ (finCongr card_D32.symm 1) = finCongr card_D32.symm 1 := by
          apply (e5 p02).injective
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          simp only [e5, Equiv.permCongr_apply, Equiv.symm_apply_apply, p02]
          congr 1
        have h2' : (e5 p02)⁻¹ (finCongr card_D32.symm 2) = finCongr card_D32.symm 0 := by
          apply (e5 p02).injective
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          simp [e5, p02]
        rw [h1', h2', TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def]
        simp [tab0, cell32]
      have hswap := SymmetricGroup.columnTabloid_relabel_swap_of_colIndex_eq k hne hcol
      rw [← e5_swap, TauCeti.YoungTableau.relabel_relabel, ← e5_mul] at hswap
      have hval := congrArg L hswap
      rw [show Equiv.swap (1 : Fin 5) 2 = p12 from rfl] at hval
      rw [map_neg, hL_strict isColumnStrict_relabel_p12_p02] at hval
      exact neg_eq_iff_eq_neg.mp hval.symm
    rw [show Equiv.swap (0 : Fin 5) 2 = p02 from rfl,
      show Equiv.swap (1 : Fin 5) 2 = p12 from rfl, hL0, hL1, hL2]
    ring
  intro heq
  have hmem : TauCeti.YoungTableau.fultonGarnir k tab0 0 1 (by rw [colLen_D32_one]; omega) ∈
      SymmetricGroup.garnirMaxColSubmodule k D32 0 := by
    rw [heq, SymmetricGroup.garnirColSubmodule_def]
    exact Submodule.subset_span ⟨tab0, 1, le_rfl, by rw [colLen_D32_one]; omega, rfl⟩
  have h01 : (1 : k) = 0 := hL_g01.symm.trans (hL_max _ hmem)
  exact one_ne_zero h01

/-- For $\lambda = (3, 2)$, over any field `k` of characteristic zero, the maximal Garnir
submodule coincides with the full Garnir submodule. -/
theorem garnirMaxSubmodule_eq_garnirSubmodule_partitionThreeTwo
    (k : Type*) [Field k] [CharZero k] :
    SymmetricGroup.garnirMaxSubmodule k (YoungDiagram.ofPartition partitionThreeTwo) =
      SymmetricGroup.garnirSubmodule k (YoungDiagram.ofPartition partitionThreeTwo) := by
  refine le_antisymm (SymmetricGroup.garnirMaxSubmodule_le_garnirSubmodule k _) ?_
  rw [← SymmetricGroup.garnirMinSubmodule_eq_garnirSubmodule,
    SymmetricGroup.garnirMinSubmodule_def]
  refine iSup_le fun c ↦ ?_
  rcases c with _ | _ | c
  · rw [SymmetricGroup.garnirMinColSubmodule_def, Submodule.span_le]
    rintro _ ⟨t, hk, rfl⟩
    rw [SetLike.mem_coe]
    have ht : t = TauCeti.YoungTableau.relabel (TauCeti.YoungTableau.relabelPerm tab0 t) tab0 :=
      (TauCeti.YoungTableau.relabel_relabelPerm tab0 t).symm
    rw [ht, ← SymmetricGroup.columnTabloidRep_fultonGarnir]
    rw [← SymmetricGroup.garnirMaxSubrepresentation_toSubmodule]
    exact (SymmetricGroup.garnirMaxSubrepresentation k D32).apply_mem_toSubmodule _ (by
      rw [SymmetricGroup.garnirMaxSubrepresentation_toSubmodule]
      exact fultonGarnir_tab0_01_mem k)
  · have hle : SymmetricGroup.garnirMinColSubmodule k D32 1 ≤
        SymmetricGroup.garnirMaxColSubmodule k D32 1 := by
      rw [SymmetricGroup.garnirMinColSubmodule_def, SymmetricGroup.garnirMaxColSubmodule_def,
        Submodule.span_le]
      rintro _ ⟨t, hk, rfl⟩
      rw [SetLike.mem_coe]
      have hcast : TauCeti.YoungTableau.fultonGarnir k t 1 1 hk =
          TauCeti.YoungTableau.fultonGarnir k t 1 (D32.colLen 2) le_rfl := by
        congr 1; exact colLen_D32_two.symm
      rw [hcast]
      exact Submodule.subset_span ⟨t, hk, rfl⟩
    rw [SymmetricGroup.garnirMaxSubmodule_def]
    exact hle.trans (le_iSup (SymmetricGroup.garnirMaxColSubmodule k D32) 1)
  · rw [SymmetricGroup.garnirMinColSubmodule_eq_bot_of_colLen_eq_zero k D32 (c + 2)
      (colLen_D32_add_three c)]
    exact bot_le

/-- Counterexample $\lambda = (3, 2)$: $M^{(3,2)}_k / G^{(3,2),\max}_k \cong S^{(3,2)}_k$ over
any field of characteristic zero, even though the conjugate partition $(3, 2)^* = (2, 2, 1)$ has
a repeated part $2 > 1$. -/
theorem garnirMaxQuotientModule_iso_spechtModule_partitionThreeTwo
    (k : Type*) [Field k] [CharZero k] :
    Nonempty (SymmetricGroup.garnirMaxQuotientModule k partitionThreeTwo ≅
      TauCeti.spechtModule (R := k) partitionThreeTwo) :=
  garnirMaxQuotientModule_iso_spechtModule_of_eq k partitionThreeTwo
    (garnirMaxSubmodule_eq_garnirSubmodule_partitionThreeTwo k)

end Papers.arxiv_2307_00587
