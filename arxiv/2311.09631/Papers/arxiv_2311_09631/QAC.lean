module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Natalie Parham,
   Francisca Vasconcelos, Henry Yuen, "On the Pauli Spectrum of QAC0", arXiv:2311.09631,
   https://arxiv.org/abs/2311.09631, DOI: https://doi.org/10.1145/3618260.3649662. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09631.Choi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QAC Circuits, Lightcone Degree Bounds, and Low-Degree Pauli Concentration

This module formalizes Section 2.5, Section 3 (excluding Section 3.2 in `Choi.lean`), and
Conjecture 1 of *On the Pauli Spectrum of QAC0* (`arXiv:2311.09631`):
- Controlled phase-flip gates `czGate` / `czUnitary` (Definition 8, `def:cz`).
- `QACCircuit n d` (Definition 9, `def:qac-circuits`) and `QAC0Family` (Definition 10).
- `QAC0SpectralConcentrationConjecture` (Conjecture 1, `conj:qac0-spetral-conc`).
- Lightcone Pauli degree bound (`lem:weight_conc_small_gates`): depth-`d` circuits with gate
  width at most `l` satisfy `W^{> l^d + 1}[Φ_{C, ψ}] = 0`.
- Gate-removal Frobenius and Pauli-weight bounds (`lem:removing_CZgates`, Claims 15--17).
- Auxiliary-free spectral concentration (`thm:anc_free_concentration`) and the general
  spectral concentration theorem with arbitrary auxiliary states
  (`thm:pauli-concentration` / `thm:low_deg_conc_formal_arb_anc`), plus Corollary 11 for
  convex combinations of `QAC` channels and the sharp counterexample at the corner `k = 1, s = 0`.

## Main definitions

* `Papers.arxiv_2311_09631.czGate`, `Papers.arxiv_2311_09631.czUnitary`:
  multi-qubit controlled phase-flip gate `CZ_S`.
* `Papers.arxiv_2311_09631.SingleQubitLayer`, `Papers.arxiv_2311_09631.CZLayer`,
  `Papers.arxiv_2311_09631.QACCircuit`, `Papers.arxiv_2311_09631.QAC0Family`:
  `QAC` and `QAC⁰` circuit models.
* `Papers.arxiv_2311_09631.QAC0SpectralConcentrationConjecture`:
  Conjecture 1 (`conj:qac0-spetral-conc`).

## Main results

* `Papers.arxiv_2311_09631.pauliWeightGt_qac_small_gates_eq_zero`:
  Lemma 13 (`lem:weight_conc_small_gates`).
* `Papers.arxiv_2311_09631.rem_cz_unitary_distance`,
  `Papers.arxiv_2311_09631.choi_distance_from_unitary_distance`,
  `Papers.arxiv_2311_09631.pauliWeightGt_of_unitary_distance`,
  `Papers.arxiv_2311_09631.removing_cz_gates_choi_dist`,
  `Papers.arxiv_2311_09631.removing_cz_gates_weight_bound`:
  Claims 15--17 and Lemma 14 (`lem:removing_CZgates`).
* `Papers.arxiv_2311_09631.qac_anc_free_pauli_concentration`:
  Theorem 12 (`thm:anc_free_concentration`).
* `Papers.arxiv_2311_09631.qac_pauli_concentration`:
  Theorems 10 and 21 (`thm:pauli-concentration`, `thm:low_deg_conc_formal_arb_anc`).
* `Papers.arxiv_2311_09631.qac_convex_comb_pauli_concentration`: Corollary 11.
-/

public section

namespace Papers.arxiv_2311_09631

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

/-! ### Controlled-Z gates (Definition 8) -/

/-- **Definition 8 (`def:cz`)**: the controlled phase-flip operator `CZ_S` acting on the qubits
in `S : Finset (Fin n)`: `CZ_S |x⟩ = (-1)^{∏_{i ∈ S} x_i} |x⟩`. -/
def czGate {n : ℕ} (S : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x => if ∀ i ∈ S, x i = true then (-1 : ℂ) else 1

theorem czGate_apply {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    czGate S x y = if x = y then (if ∀ i ∈ S, x i = true then (-1 : ℂ) else 1) else 0 := by
  simp [czGate, Matrix.diagonal_apply]

theorem czGate_isHermitian {n : ℕ} (S : Finset (Fin n)) : (czGate S).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, czGate_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

theorem czGate_mul_self {n : ℕ} (S : Finset (Fin n)) : czGate S * czGate S = 1 := by
  ext x y
  simp only [czGate, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem czGate_mem_unitaryGroup {n : ℕ} (S : Finset (Fin n)) :
    czGate S ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, (czGate_isHermitian S).eq, czGate_mul_self]

/-- The controlled phase-flip gate `CZ_S` as an element of the unitary group. -/
def czUnitary {n : ℕ} (S : Finset (Fin n)) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨czGate S, czGate_mem_unitaryGroup S⟩

theorem czUnitary_val {n : ℕ} (S : Finset (Fin n)) :
    (czUnitary S : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = czGate S := by rfl

theorem czGate_comm {n : ℕ} (S T : Finset (Fin n)) :
    czGate S * czGate T = czGate T * czGate S := by
  ext x y
  simp only [czGate, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> ring

theorem frobeniusNormSq_one_sub_czGate {n : ℕ} (S : Finset (Fin n)) :
    frobeniusNormSq (1 - czGate S) = 4 * (2 : ℝ) ^ (n - S.card) := by
  have hentry (x y : Fin n → Bool) :
      (1 - czGate S) x y = if x = y ∧ ∀ i ∈ S, x i = true then (2 : ℂ) else 0 := by
    simp only [Matrix.sub_apply, Matrix.one_apply, czGate_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases hS : ∀ i ∈ S, x i = true
      · simp only [↓reduceIte, true_and]
        rw [ite_eq_left hS, ite_eq_left hS]; norm_num
      · simp [hS]
    · simp [hxy]
  rw [frobeniusNormSq_eq_sum]
  simp only [hentry]
  have hrow (x : Fin n → Bool) :
      (∑ y : Fin n → Bool, ‖if x = y ∧ ∀ i ∈ S, x i = true then (2 : ℂ) else 0‖ ^ 2) =
        if ∀ i ∈ S, x i = true then (4 : ℝ) else 0 := by
    rw [Finset.sum_eq_single x
      (fun y _ hy => by simp [Ne.symm hy])
      (by simp)]
    simp only [true_and]
    split_ifs <;> norm_num
  simp_rw [hrow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  -- Count `{x : Fin n → Bool | ∀ i ∈ S, x i = true}` via `subsetSplitEquiv S`
  have hcard : #{x : Fin n → Bool | ∀ i ∈ S, x i = true} = 2 ^ (n - S.card) := by
    let e := subsetSplitEquiv S
    have hbij : #{x : Fin n → Bool | ∀ i ∈ S, x i = true} =
        Fintype.card ({i : Fin n // i ∉ S} → Bool) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x _ => (e x).2) (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun r _ => ?_)
      · apply e.injective
        refine Prod.ext ?_ heq
        ext ⟨i, hi⟩
        have h1 := (Finset.mem_filter.mp hx₁).2 i hi
        have h2 := (Finset.mem_filter.mp hx₂).2 i hi
        simpa [e] using h1.trans h2.symm
      · refine ⟨e.symm (fun _ => true, r), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          have h := congrFun (congrArg Prod.fst (e.apply_symm_apply (fun _ => true, r))) ⟨i, hi⟩
          rw [subsetSplitEquiv_apply_fst] at h
          exact h
        · exact congrArg Prod.snd (e.apply_symm_apply (fun _ => true, r))
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  rw [hcard, mul_comm]
  norm_cast

/-! ### QAC and QAC⁰ circuits (Definitions 9 and 10) -/

/-- A layer of single-qubit unitaries acting independently on each of `n` qubits. -/
abbrev SingleQubitLayer (n : ℕ) : Type := Fin n → unitaryGroup Bool ℂ

namespace SingleQubitLayer

/-- The `n`-qubit unitary matrix `⊗_{i=1}^n L_i` of a single-qubit layer. -/
noncomputable def toMatrix {n : ℕ} (L : SingleQubitLayer n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun x y => ∏ i : Fin n, (L i : Matrix Bool Bool ℂ) (x i) (y i)

theorem toMatrix_mul {n : ℕ} (L₁ L₂ : SingleQubitLayer n) :
    L₁.toMatrix * L₂.toMatrix = SingleQubitLayer.toMatrix (fun i => L₁ i * L₂ i) := by
  ext x z
  simp only [Matrix.mul_apply, toMatrix]
  have h : (∑ y : Fin n → Bool,
      (∏ i : Fin n, (L₁ i : Matrix Bool Bool ℂ) (x i) (y i)) *
      (∏ i : Fin n, (L₂ i : Matrix Bool Bool ℂ) (y i) (z i))) =
      ∑ y : Fin n → Bool,
        ∏ i : Fin n, (L₁ i : Matrix Bool Bool ℂ) (x i) (y i) *
          (L₂ i : Matrix Bool Bool ℂ) (y i) (z i) :=
    Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
  rw [h]
  exact (Fintype.prod_sum fun i b =>
    (L₁ i : Matrix Bool Bool ℂ) (x i) b * (L₂ i : Matrix Bool Bool ℂ) b (z i)).symm.trans
      (Finset.prod_congr rfl fun i _ => by simp [Matrix.mul_apply])

theorem toMatrix_conjTranspose {n : ℕ} (L : SingleQubitLayer n) :
    L.toMatrixᴴ = SingleQubitLayer.toMatrix (fun i => star (L i)) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, toMatrix, star_prod]
  rfl

theorem toMatrix_one {n : ℕ} :
    SingleQubitLayer.toMatrix (fun _ : Fin n => (1 : unitaryGroup Bool ℂ)) = 1 := by
  ext x y
  simp only [toMatrix, Submonoid.coe_one, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem toMatrix_mem_unitaryGroup {n : ℕ} (L : SingleQubitLayer n) :
    L.toMatrix ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, toMatrix_conjTranspose, toMatrix_mul]
  have h : (fun i => L i * star (L i)) = fun _ => 1 := funext fun i => by
    exact Subtype.ext (mem_unitaryGroup_iff.mp (L i).2)
  rw [h, toMatrix_one]

/-- The `n`-qubit unitary of a single-qubit layer. -/
noncomputable def toUnitary {n : ℕ} (L : SingleQubitLayer n) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨L.toMatrix, L.toMatrix_mem_unitaryGroup⟩

theorem toUnitary_val {n : ℕ} (L : SingleQubitLayer n) :
    (L.toUnitary : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = L.toMatrix := by rfl

/-- Restricting a single-qubit layer to a subset `T` of qubits (identity off `T`). -/
def restrict {n : ℕ} (L : SingleQubitLayer n) (T : Finset (Fin n)) : SingleQubitLayer n :=
  fun i => if i ∈ T then L i else 1

theorem mul_restrict_compl {n : ℕ} (L : SingleQubitLayer n) (T : Finset (Fin n)) :
    (L.restrict Tᶜ).toUnitary * (L.restrict T).toUnitary = L.toUnitary := by
  apply Subtype.ext
  change (L.restrict Tᶜ).toMatrix * (L.restrict T).toMatrix = L.toMatrix
  rw [toMatrix_mul]
  have hfun : (fun i => L.restrict Tᶜ i * L.restrict T i) = L := by
    funext i
    by_cases hi : i ∈ T <;> simp [restrict, hi]
  rw [hfun]

end SingleQubitLayer

/-- A layer of multi-qubit `CZ` gates acting on pairwise-disjoint subsets of qubits. -/
structure CZLayer (n : ℕ) where
  /-- The list of qubit subsets acted on by `CZ` gates in this layer. -/
  gates : List (Finset (Fin n))
  /-- Distinct `CZ` gates within the same layer act on disjoint sets of qubits. -/
  pairwise_disjoint : gates.Pairwise Disjoint

namespace CZLayer

/-- The number of multi-qubit `CZ` gates in a layer. -/
def size {n : ℕ} (M : CZLayer n) : ℕ := M.gates.length

theorem size_eq {n : ℕ} (M : CZLayer n) : M.size = M.gates.length := by rfl

/-- The `n`-qubit unitary implemented by a `CZ` layer. -/
def toUnitary {n : ℕ} (M : CZLayer n) : unitaryGroup (Fin n → Bool) ℂ :=
  (M.gates.map czUnitary).prod

theorem toUnitary_eq {n : ℕ} (M : CZLayer n) :
    M.toUnitary = (M.gates.map czUnitary).prod := by rfl

/-- Removing all `CZ` gates of width at least `l` from a layer. -/
def removeLarge {n : ℕ} (M : CZLayer n) (l : ℕ) : CZLayer n where
  gates := M.gates.filter (fun G => decide (G.card < l))
  pairwise_disjoint := M.pairwise_disjoint.filter _

theorem removeLarge_gates {n : ℕ} (M : CZLayer n) (l : ℕ) :
    (M.removeLarge l).gates = M.gates.filter (fun G => decide (G.card < l)) := by rfl

/-- Keeping only gates intersecting a set `T`. -/
def filterIntersecting {n : ℕ} (M : CZLayer n) (T : Finset (Fin n)) : CZLayer n where
  gates := M.gates.filter (fun G => decide ((G ∩ T).Nonempty))
  pairwise_disjoint := M.pairwise_disjoint.filter _

/-- Keeping only gates disjoint from a set `T`. -/
def filterDisjoint {n : ℕ} (M : CZLayer n) (T : Finset (Fin n)) : CZLayer n where
  gates := M.gates.filter (fun G => decide (Disjoint G T))
  pairwise_disjoint := M.pairwise_disjoint.filter _

theorem toUnitary_eq_mul_filter {n : ℕ} (M : CZLayer n) (p : Finset (Fin n) → Bool) :
    M.toUnitary =
      ((M.gates.filter (fun G => !p G)).map czUnitary).prod *
        ((M.gates.filter p).map czUnitary).prod := by
  have hcomm : ∀ a b : unitaryGroup (Fin n → Bool) ℂ,
      (∃ S, a = czUnitary S) → (∃ T, b = czUnitary T) → a * b = b * a := by
    rintro a b ⟨S, rfl⟩ ⟨T, rfl⟩
    exact Subtype.ext (czGate_comm S T)
  have haux : ∀ (l : List (Finset (Fin n))),
      (l.map czUnitary).prod =
        ((l.filter (fun G => !p G)).map czUnitary).prod *
          ((l.filter p).map czUnitary).prod := by
    intro l
    induction l with
    | nil => simp
    | cons G gs ih =>
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      cases hp : p G
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.prod_cons,
          ih, mul_assoc]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons, ih]
        -- Commute `czUnitary G` past `((gs.filter (!p)).map czUnitary).prod`
        have hswap : ∀ (ks : List (Finset (Fin n))),
            czUnitary G * (ks.map czUnitary).prod = (ks.map czUnitary).prod * czUnitary G := by
          intro ks
          induction ks with
          | nil => simp
          | cons K ks ihk =>
            simp only [List.map_cons, List.prod_cons]
            rw [← mul_assoc, hcomm (czUnitary G) (czUnitary K) ⟨G, rfl⟩ ⟨K, rfl⟩,
              mul_assoc, ihk, ← mul_assoc]
        rw [← mul_assoc, hswap, mul_assoc]
  exact haux M.gates

end CZLayer

/-- **Definition 9 (`def:qac-circuits`)**: a depth-`d` `QAC` circuit on `n` qubits, consisting of
`d` layers of pairwise-disjoint `CZ` gates interleaved with `d + 1` single-qubit layers
`L_0, M_1, L_1, ..., M_d, L_d`. -/
structure QACCircuit (n d : ℕ) where
  /-- Single-qubit layers `L_0, L_1, ..., L_d`. -/
  singleLayers : Fin (d + 1) → SingleQubitLayer n
  /-- Multi-qubit `CZ` layers `M_1, ..., M_d`. -/
  czLayers : Fin d → CZLayer n

namespace QACCircuit

/-- The **size** of a `QAC` circuit: the total number of multi-qubit `CZ` gates. -/
def size {n d : ℕ} (C : QACCircuit n d) : ℕ :=
  ∑ j : Fin d, (C.czLayers j).size

theorem size_eq {n d : ℕ} (C : QACCircuit n d) :
    C.size = ∑ j : Fin d, (C.czLayers j).size := by rfl

/-- Dropping the first single-qubit layer `L_0` and first `CZ` layer `M_1`. -/
def tail {n d : ℕ} (C : QACCircuit n (d + 1)) : QACCircuit n d where
  singleLayers := fun i => C.singleLayers i.succ
  czLayers := fun j => C.czLayers j.succ

theorem tail_singleLayers {n d : ℕ} (C : QACCircuit n (d + 1)) (i : Fin (d + 1)) :
    C.tail.singleLayers i = C.singleLayers i.succ := by rfl

theorem tail_czLayers {n d : ℕ} (C : QACCircuit n (d + 1)) (j : Fin d) :
    C.tail.czLayers j = C.czLayers j.succ := by rfl

/-- The `n`-qubit unitary transformation implemented by a `QAC` circuit
`L_0 M_1 L_1 ... M_d L_d` (`L_0` applied first, `L_d` applied last). -/
noncomputable def unitary {n : ℕ} : ∀ {d : ℕ}, QACCircuit n d → unitaryGroup (Fin n → Bool) ℂ
  | 0, C => (C.singleLayers 0).toUnitary
  | _ + 1, C => C.tail.unitary * (C.czLayers 0).toUnitary * (C.singleLayers 0).toUnitary

theorem unitary_zero {n : ℕ} (C : QACCircuit n 0) :
    C.unitary = (C.singleLayers 0).toUnitary := by rfl

theorem unitary_succ {n d : ℕ} (C : QACCircuit n (d + 1)) :
    C.unitary = C.tail.unitary * (C.czLayers 0).toUnitary * (C.singleLayers 0).toUnitary := by rfl

/-- Removing all `CZ` gates acting on at least `l` qubits from a `QAC` circuit. -/
def removeLargeGates {n d : ℕ} (C : QACCircuit n d) (l : ℕ) : QACCircuit n d where
  singleLayers := C.singleLayers
  czLayers := fun j => (C.czLayers j).removeLarge l

theorem removeLargeGates_singleLayers {n d : ℕ} (C : QACCircuit n d) (l : ℕ) (i : Fin (d + 1)) :
    (C.removeLargeGates l).singleLayers i = C.singleLayers i := by rfl

theorem removeLargeGates_czLayers {n d : ℕ} (C : QACCircuit n d) (l : ℕ) (j : Fin d) :
    (C.removeLargeGates l).czLayers j = (C.czLayers j).removeLarge l := by rfl

theorem removeLargeGates_tail {n d : ℕ} (C : QACCircuit n (d + 1)) (l : ℕ) :
    (C.removeLargeGates l).tail = C.tail.removeLargeGates l := by rfl

/-- The list of all `CZ` gates of width at least `l` in a `QAC` circuit. -/
def largeGates {n d : ℕ} (C : QACCircuit n d) (l : ℕ) : List (Finset (Fin n)) :=
  (List.finRange d).flatMap fun j => (C.czLayers j).gates.filter (fun G => decide (l ≤ G.card))

theorem largeGates_zero {n : ℕ} (C : QACCircuit n 0) (l : ℕ) :
    C.largeGates l = [] := by rfl

theorem largeGates_succ_length {n d : ℕ} (C : QACCircuit n (d + 1)) (l : ℕ) :
    (C.largeGates l).length =
      (C.tail.largeGates l).length +
        ((C.czLayers 0).gates.filter (fun G => decide (l ≤ G.card))).length := by
  simp only [largeGates, tail, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
    List.length_append]
  exact Nat.add_comm _ _

theorem size_eq_sum_filter {n d : ℕ} (C : QACCircuit n d) (l : ℕ) :
    (C.removeLargeGates l).size + (C.largeGates l).length = C.size := by
  have hfinRange : ∀ {m : ℕ} (f : Fin m → ℕ),
      ((List.finRange m).map f).sum = ∑ j : Fin m, f j := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      simp only [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))
  have hlen : ∀ (ls : List (Finset (Fin n))) (p : Finset (Fin n) → Bool),
      (ls.filter p).length + (ls.filter (fun x => !p x)).length = ls.length := by
    intro ls p
    induction ls with
    | nil => simp
    | cons a t ih => cases hp : p a <;> simp [hp] <;> omega
  simp only [size, removeLargeGates, CZLayer.size, CZLayer.removeLarge, largeGates,
    List.length_flatMap, hfinRange]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hlen (C.czLayers j).gates (fun G => decide (G.card < l))
  have hnot : (fun G : Finset (Fin n) => !decide (G.card < l)) =
      (fun G => decide (l ≤ G.card)) := by
    funext G
    by_cases hG : G.card < l
    · simp [hG, show ¬(l ≤ G.card) by omega]
    · simp [hG, show l ≤ G.card by omega]
  rw [hnot] at h
  exact h

end QACCircuit

/-- **Definition 10 (`QAC⁰` circuits)**: a `QAC⁰` circuit family `{C_n}_{n ∈ ℕ}` has depth
bounded by a constant `d : ℕ`. -/
structure QAC0Family where
  /-- Constant depth bound `d`. -/
  depth : ℕ
  /-- The `n`-th circuit in the family, acting on `n` qubits with depth `depth`. -/
  circuit : (n : ℕ) → QACCircuit n depth

/-- **Conjecture 1 (`conj:qac0-spetral-conc`, Spectral concentration for `QAC⁰`)**:
every depth-`d`, size-`s` `QAC` circuit on `n` input qubits and polynomially many auxiliary qubits
has exponentially small Pauli weight above degree `k`. -/
def QAC0SpectralConcentrationConjecture : Prop :=
  ∃ (c₁ c₂ : ℝ) (deg : ℕ), 0 < c₁ ∧ 0 < c₂ ∧
    ∀ {n a d : ℕ} (h : 1 ≤ n + a), 1 ≤ d → ∀ (C : QACCircuit (n + a) d)
      (ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) (hψ : Cslib.Quantum.IsDensityMatrix ψ)
      (k : ℕ), 2 ≤ k →
      pauliWeightGt k (unitaryChoiRep h C.unitary hψ) ≤
        c₁ * ((C.size : ℝ) + 1) ^ deg * (2 : ℝ) ^ (-c₂ * (k : ℝ) ^ ((d : ℝ)⁻¹))

/-! ### Support of operators and Lemma 13 (`lem:weight_conc_small_gates`) -/

/-- A matrix `U` on `m` qubits is **supported on `T`** if it acts as the identity outside `T`,
i.e., `U = (A ⊗ I_{Tᶜ})` up to the coordinate split `subsetSplitEquiv T`. -/
def SupportedOn {m : ℕ} (T : Finset (Fin m))
    (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) : Prop :=
  ∃ A : Matrix ({i : Fin m // i ∈ T} → Bool) ({i : Fin m // i ∈ T} → Bool) ℂ,
    U = (A ⊗ₖ (1 : Matrix ({i : Fin m // i ∉ T} → Bool) _ ℂ)).submatrix
      (subsetSplitEquiv T) (subsetSplitEquiv T)

theorem supportedOn_apply {m : ℕ} {T : Finset (Fin m)}
    {U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hU : SupportedOn T U) :
    ∃ A : Matrix ({i : Fin m // i ∈ T} → Bool) ({i : Fin m // i ∈ T} → Bool) ℂ,
      ∀ x y, U x y =
        A (fun i => x i.1) (fun i => y i.1) *
          if (fun i : {i // i ∉ T} => x i.1) = (fun i => y i.1) then 1 else 0 := by
  obtain ⟨A, rfl⟩ := hU
  refine ⟨A, fun x y => ?_⟩
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem supportedOn_one {m : ℕ} (T : Finset (Fin m)) :
    SupportedOn T (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :=
  ⟨1, by rw [one_kronecker_one, submatrix_one_equiv]⟩

theorem supportedOn_mul {m : ℕ} {T : Finset (Fin m)}
    {U V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hU : SupportedOn T U) (hV : SupportedOn T V) : SupportedOn T (U * V) := by
  obtain ⟨A, rfl⟩ := hU
  obtain ⟨B, rfl⟩ := hV
  exact ⟨A * B, by rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]⟩

theorem supportedOn_mono {m : ℕ} {T₁ T₂ : Finset (Fin m)} (hT : T₁ ⊆ T₂)
    {U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hU : SupportedOn T₁ U) :
    SupportedOn T₂ U := by
  obtain ⟨A, rfl⟩ := hU
  -- Construct `B` on `T₂` acting as `A` on `T₁` and identity on `T₂ \ T₁`
  let B : Matrix ({i : Fin m // i ∈ T₂} → Bool) ({i : Fin m // i ∈ T₂} → Bool) ℂ :=
    fun u v =>
      A (fun i => u ⟨i.1, hT i.2⟩) (fun i => v ⟨i.1, hT i.2⟩) *
        if ∀ i : {i : Fin m // i ∈ T₂}, i.1 ∉ T₁ → u i = v i then 1 else 0
  refine ⟨B, ?_⟩
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply,
    subsetSplitEquiv_apply_fst, subsetSplitEquiv_apply_snd, B, mul_assoc]
  congr 1
  by_cases h1 : (fun i : {i : Fin m // i ∉ T₁} => x i.1) = (fun i => y i.1)
  · have h2 : ∀ a ∈ T₂, a ∉ T₁ → x a = y a :=
      fun a _ ha => congrFun h1 ⟨a, ha⟩
    have h3 : (fun i : {i : Fin m // i ∉ T₂} => x i.1) = (fun i => y i.1) :=
      funext fun i => congrFun h1 ⟨i.1, fun hi => i.2 (hT hi)⟩
    simp only [h1, h3, ↓reduceIte, mul_one, Subtype.forall]
    rw [ite_eq_left h2]
  · rw [ite_eq_right h1]
    have hne : ∃ i : Fin m, i ∉ T₁ ∧ x i ≠ y i := by
      have := Function.ne_iff.mp h1
      obtain ⟨⟨i, hi⟩, hxy⟩ := this
      exact ⟨i, hi, hxy⟩
    obtain ⟨i, hi1, hxy⟩ := hne
    by_cases hi2 : i ∈ T₂
    · simp only [Subtype.forall, mul_ite, mul_one, mul_zero, right_eq_ite_iff, zero_ne_one,
        imp_false, not_forall]
      exact fun _ => ⟨i, hi2, hi1, hxy⟩
    · have : (fun j : {j : Fin m // j ∉ T₂} => x j.1) ≠ (fun j => y j.1) :=
        fun h => hxy (congrFun h ⟨i, hi2⟩)
      simp [this]

theorem supportedOn_comm {m : ℕ} {T₁ T₂ : Finset (Fin m)} (hdisj : Disjoint T₁ T₂)
    {U V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hU : SupportedOn T₁ U) (hV : SupportedOn T₂ V) : U * V = V * U := by
  obtain ⟨A, hA⟩ := supportedOn_apply hU
  obtain ⟨B, hB⟩ := supportedOn_apply hV
  ext x z
  simp only [Matrix.mul_apply, hA, hB]
  -- In `U x y * V y z`, `y` is uniquely determined: `y = z` on `T₁`? No, `y = x` off `T₁` and `y =
  -- z` off `T₂`!
  -- Specifically, `y` agrees with `z` on `T₁` (since `T₁ ∩ T₂ = ∅`, so `T₁ ⊆ T₂ᶜ`) and with `x` off
  -- `T₁`!
  let y₀ : Fin m → Bool := fun i => if i ∈ T₁ then z i else x i
  let y₁ : Fin m → Bool := fun i => if i ∈ T₂ then z i else x i
  have hL : ∀ y : Fin m → Bool,
      ((fun i : {i // i ∉ T₁} => x i.1) = (fun i => y i.1) ∧
       (fun i : {i // i ∉ T₂} => y i.1) = (fun i => z i.1)) ↔
      (y = y₀ ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i) := by
    intro y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun i => ?_, fun i hi1 hi2 => ?_⟩
      · by_cases hi : i ∈ T₁
        · have hi2 : i ∉ T₂ := Finset.disjoint_left.mp hdisj hi
          simp [y₀, hi, congrFun h2 ⟨i, hi2⟩]
        · simp [y₀, hi, (congrFun h1 ⟨i, hi⟩).symm]
      · exact (congrFun h1 ⟨i, hi1⟩).trans (congrFun h2 ⟨i, hi2⟩)
    · rintro ⟨rfl, hxz⟩
      refine ⟨funext fun ⟨i, hi⟩ => by simp [y₀, hi], funext fun ⟨i, hi⟩ => ?_⟩
      by_cases hi1 : i ∈ T₁
      · simp [y₀, hi1]
      · simp [y₀, hi1, hxz i hi1 hi]
  have hR : ∀ y : Fin m → Bool,
      ((fun i : {i // i ∉ T₂} => x i.1) = (fun i => y i.1) ∧
       (fun i : {i // i ∉ T₁} => y i.1) = (fun i => z i.1)) ↔
      (y = y₁ ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i) := by
    intro y
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun i => ?_, fun i hi1 hi2 => ?_⟩
      · by_cases hi : i ∈ T₂
        · have hi1 : i ∉ T₁ := Finset.disjoint_right.mp hdisj hi
          simp [y₁, hi, congrFun h2 ⟨i, hi1⟩]
        · simp [y₁, hi, (congrFun h1 ⟨i, hi⟩).symm]
      · exact (congrFun h1 ⟨i, hi2⟩).trans (congrFun h2 ⟨i, hi1⟩)
    · rintro ⟨rfl, hxz⟩
      refine ⟨funext fun ⟨i, hi⟩ => by simp [y₁, hi], funext fun ⟨i, hi⟩ => ?_⟩
      by_cases hi2 : i ∈ T₂
      · simp [y₁, hi2]
      · simp [y₁, hi2, hxz i hi hi2]
  have hsimpL (y : Fin m → Bool) :
      (A (fun i => x i.1) (fun i => y i.1) *
        (if (fun i : {i // i ∉ T₁} => x i.1) = (fun i => y i.1) then 1 else 0)) *
      (B (fun i => y i.1) (fun i => z i.1) *
        (if (fun i : {i // i ∉ T₂} => y i.1) = (fun i => z i.1) then 1 else 0)) =
      if y = y₀ ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i then
        A (fun i => x i.1) (fun i => z i.1) * B (fun i => x i.1) (fun i => z i.1) else 0 := by
    by_cases hcond : (fun i : {i // i ∉ T₁} => x i.1) = (fun i => y i.1) ∧
        (fun i : {i // i ∉ T₂} => y i.1) = (fun i => z i.1)
    · have hcond' := (hL y).mp hcond
      rw [ite_eq_left hcond.1, ite_eq_left hcond.2, ite_eq_left hcond']
      have hyT1 : (fun i : {i // i ∈ T₁} => y i.1) = (fun i => z i.1) := by
        ext ⟨i, hi⟩; simp [hcond'.1, y₀, hi]
      have hyT2 : (fun i : {i // i ∈ T₂} => y i.1) = (fun i => x i.1) := by
        ext ⟨i, hi⟩; simp [hcond'.1, y₀, Finset.disjoint_right.mp hdisj hi]
      rw [hyT1, hyT2]; ring
    · have hcond' : ¬(y = y₀ ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i) := fun h => hcond ((hL y).mpr h)
      rw [ite_eq_right hcond']
      by_cases h1 : (fun i : {i // i ∉ T₁} => x i.1) = (fun i => y i.1)
      · have h2 : (fun i : {i // i ∉ T₂} => y i.1) ≠ (fun i => z i.1) := fun h => hcond ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  have hsimpR (y : Fin m → Bool) :
      (B (fun i => x i.1) (fun i => y i.1) *
        (if (fun i : {i // i ∉ T₂} => x i.1) = (fun i => y i.1) then 1 else 0)) *
      (A (fun i => y i.1) (fun i => z i.1) *
        (if (fun i : {i // i ∉ T₁} => y i.1) = (fun i => z i.1) then 1 else 0)) =
      if y = y₁ ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i then
        A (fun i => x i.1) (fun i => z i.1) * B (fun i => x i.1) (fun i => z i.1) else 0 := by
    by_cases hcond : (fun i : {i // i ∉ T₂} => x i.1) = (fun i => y i.1) ∧
        (fun i : {i // i ∉ T₁} => y i.1) = (fun i => z i.1)
    · have hcond' := (hR y).mp hcond
      rw [ite_eq_left hcond.1, ite_eq_left hcond.2, ite_eq_left hcond']
      have hyT2 : (fun i : {i // i ∈ T₂} => y i.1) = (fun i => z i.1) := by
        ext ⟨i, hi⟩; simp [hcond'.1, y₁, hi]
      have hyT1 : (fun i : {i // i ∈ T₁} => y i.1) = (fun i => x i.1) := by
        ext ⟨i, hi⟩; simp [hcond'.1, y₁, Finset.disjoint_left.mp hdisj hi]
      rw [hyT1, hyT2]; ring
    · have hcond' : ¬(y = y₁ ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i) := fun h => hcond ((hR y).mpr h)
      rw [ite_eq_right hcond']
      by_cases h1 : (fun i : {i // i ∉ T₂} => x i.1) = (fun i => y i.1)
      · have h2 : (fun i : {i // i ∉ T₁} => y i.1) ≠ (fun i => z i.1) := fun h => hcond ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  calc (∑ y : Fin m → Bool, (A (fun i => x i.1) (fun i => y i.1) *
          (if (fun i : {i // i ∉ T₁} => x i.1) = (fun i => y i.1) then 1 else 0)) *
        (B (fun i => y i.1) (fun i => z i.1) *
          (if (fun i : {i // i ∉ T₂} => y i.1) = (fun i => z i.1) then 1 else 0)))
      = ∑ y : Fin m → Bool, if y = y₀ ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i then
          A (fun i => x i.1) (fun i => z i.1) * B (fun i => x i.1) (fun i => z i.1) else 0 :=
        Finset.sum_congr rfl fun y _ => hsimpL y
    _ = ∑ y : Fin m → Bool, if y = y₁ ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i then
          A (fun i => x i.1) (fun i => z i.1) * B (fun i => x i.1) (fun i => z i.1) else 0 := by
        have hcollapse : ∀ y₀' : Fin m → Bool,
            (∑ y : Fin m → Bool, if y = y₀' ∧ ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i then
              A (fun i => x i.1) (fun i => z i.1) * B (fun i => x i.1) (fun i => z i.1) else 0) =
            if ∀ i, i ∉ T₁ → i ∉ T₂ → x i = z i then
              A (fun i => x i.1) (fun i => z i.1) * B (fun i => x i.1) (fun i => z i.1) else 0 := by
          intro y₀'
          rw [Finset.sum_eq_single y₀' (fun y _ hy => by simp [hy]) (by simp)]
          simp
        rw [hcollapse y₀, hcollapse y₁]
    _ = _ := Finset.sum_congr rfl fun y _ => (hsimpR y).symm

theorem supportedOn_singleQubitLayer_restrict {m : ℕ} (L : SingleQubitLayer m) (T : Finset (Fin m))
    :
    SupportedOn T (L.restrict T).toMatrix := by
  let A : Matrix ({i : Fin m // i ∈ T} → Bool) ({i : Fin m // i ∈ T} → Bool) ℂ :=
    fun u v => ∏ i : {i : Fin m // i ∈ T}, (L i.1 : Matrix Bool Bool ℂ) (u i) (v i)
  refine ⟨A, ?_⟩
  ext x y
  simp only [SingleQubitLayer.toMatrix, SingleQubitLayer.restrict, Matrix.submatrix_apply,
    Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply, subsetSplitEquiv_apply_fst,
    subsetSplitEquiv_apply_snd, A]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i ∈ T)]
  congr 1
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨i, hi⟩ _ => ⟨i, by simp [hi], rfl⟩)
      (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  · by_cases h : (fun i : {i : Fin m // i ∉ T} => x i.1) = (fun i => y i.1)
    · rw [ite_eq_left h]
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' : i ∉ T := (Finset.mem_filter.mp hi).2
      have hxy : x i = y i := congrFun h ⟨i, hi'⟩
      simp [hi', hxy]
    · rw [ite_eq_right h]
      obtain ⟨⟨i, hi⟩, hxy⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) (by simp [hi, hxy])

theorem supportedOn_czGate {m : ℕ} (G : Finset (Fin m)) : SupportedOn G (czGate G) := by
  let A : Matrix ({i : Fin m // i ∈ G} → Bool) ({i : Fin m // i ∈ G} → Bool) ℂ :=
    Matrix.diagonal fun u => if ∀ i, u i = true then (-1 : ℂ) else 1
  refine ⟨A, ?_⟩
  ext x y
  simp only [czGate_apply, Matrix.submatrix_apply, Matrix.kroneckerMap, Matrix.of_apply,
    Matrix.one_apply, subsetSplitEquiv_apply_fst, subsetSplitEquiv_apply_snd, A,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Subtype.forall, mul_one]
  · rw [ite_eq_right hxy]
    have : ¬((fun i : {i // i ∈ G} => x i.1) = (fun i => y i.1) ∧
        (fun i : {i // i ∉ G} => x i.1) = (fun i => y i.1)) := by
      rintro ⟨h1, h2⟩
      apply hxy
      ext i
      by_cases hi : i ∈ G
      · exact congrFun h1 ⟨i, hi⟩
      · exact congrFun h2 ⟨i, hi⟩
    by_cases h1 : (fun i : {i // i ∈ G} => x i.1) = (fun i => y i.1)
    · have h2 : (fun i : {i // i ∉ G} => x i.1) ≠ (fun i => y i.1) := fun h => this ⟨h1, h⟩
      simp [h2]
    · simp [h1]

/-- **Lightcone factorization**: for any depth-`d` `QAC` circuit `C` on `m` qubits (`1 ≤ m`) whose
gates each have width at most `l` (`1 ≤ l`), there exist a qubit subset `T` of size `|T| ≤ l^d`
containing the output qubit `out`, a unitary `V` supported on `{out}ᶜ`, and a unitary `U_L`
supported on `T` such that `C = V * U_L`. -/
theorem qac_lightcone_factorization {m : ℕ} (hm : 1 ≤ m) {l : ℕ} (hl : 1 ≤ l) :
    ∀ {d : ℕ} (C : QACCircuit m d),
      (∀ (j : Fin d), ∀ G ∈ (C.czLayers j).gates, G.card ≤ l) →
      ∃ (T : Finset (Fin m)) (V U_L : unitaryGroup (Fin m → Bool) ℂ),
        ⟨m - 1, by omega⟩ ∈ T ∧ T.card ≤ l ^ d ∧
        SupportedOn ({⟨m - 1, by omega⟩}ᶜ : Finset (Fin m)) (V : Matrix _ _ ℂ) ∧
        SupportedOn T (U_L : Matrix _ _ ℂ) ∧
        C.unitary = V * U_L
  | 0, C, _ => by
    let out : Fin m := ⟨m - 1, by omega⟩
    let L := C.singleLayers 0
    refine ⟨{out}, (L.restrict {out}ᶜ).toUnitary, (L.restrict {out}).toUnitary,
      Finset.mem_singleton_self out, by simp,
      supportedOn_singleQubitLayer_restrict L {out}ᶜ,
      supportedOn_singleQubitLayer_restrict L {out}, ?_⟩
    exact (L.mul_restrict_compl {out}).symm
  | d + 1, C, hwidth => by
    let out : Fin m := ⟨m - 1, by omega⟩
    obtain ⟨T', V', U_L', hout, hcard', hV', hUL', hfac⟩ :=
      qac_lightcone_factorization hm hl C.tail (fun j G hG => hwidth j.succ G hG)
    let M := C.czLayers 0
    let L := C.singleLayers 0
    let T : Finset (Fin m) :=
      T' ∪ (M.gates.filter (fun G => decide ((G ∩ T').Nonempty))).foldr (· ∪ ·) ∅
    have hT'_sub : T' ⊆ T := Finset.subset_union_left
    have hmem_fold : ∀ (gs : List (Finset (Fin m))) (q : Fin m),
        q ∈ gs.foldr (· ∪ ·) ∅ ↔ ∃ G ∈ gs, q ∈ G := by
      intro gs q
      induction gs with
      | nil => simp
      | cons G gs ih => simp [ih]
    -- Size bound: `|T| ≤ l * |T'| ≤ l^(d + 1)`
    have hcard_T : T.card ≤ l ^ (d + 1) := by
      -- Every `q ∈ T` either lies in a gate `G ∈ M.gates` intersecting `T'` (there are ≤ `|T'|`
      -- such
      -- gates because they are pairwise disjoint, and each has size `≤ l`), or in `T'` not in any
      -- such gate.
      let hit := M.gates.filter (fun G => decide ((G ∩ T').Nonempty))
      have hT_sub_biUnion : T ⊆ T' ∪ hit.toFinset.biUnion id := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq
        · exact Finset.mem_union_left _ hq
        · rw [hmem_fold] at hq
          obtain ⟨G, hG, hqG⟩ := hq
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨G, List.mem_toFinset.mpr hG, hqG⟩)
      -- Even simpler: pick for each `G ∈ hit` a witness `w(G) ∈ G ∩ T'`, or bound `|T' \ ⋃ hit| +
      -- |⋃ hit|`!
      have hdisj_hit : hit.Pairwise Disjoint := M.pairwise_disjoint.filter _
      have hnodup_hit : hit.Nodup := by
        -- Distinct gates in `hit` are nonempty and pairwise disjoint, hence distinct
        refine hdisj_hit.imp_of_mem ?_
        intro G₁ G₂ hG₁ hG₂ hd heq
        subst heq
        have hne : (G₁ ∩ T').Nonempty := of_decide_eq_true (List.mem_filter.mp hG₁).2
        obtain ⟨q, hq⟩ := hne
        exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp hq).1
      -- Bound `T.card` by splitting into `G ∈ hit` (each has ≥ 1 element of `T'` and ≤ `l` total)
      -- and `T' \ hit.biUnion`:
      have hstep : T.card ≤ (T' \ hit.toFinset.biUnion id).card +
          ∑ G ∈ hit.toFinset, G.card := by
        calc T.card
            ≤ (T' ∪ hit.toFinset.biUnion id).card := Finset.card_le_card hT_sub_biUnion
          _ = ((T' \ hit.toFinset.biUnion id) ∪ hit.toFinset.biUnion id).card := by
              rw [Finset.sdiff_union_self_eq_union]
          _ ≤ (T' \ hit.toFinset.biUnion id).card + (hit.toFinset.biUnion id).card :=
              Finset.card_union_le _ _
          _ ≤ (T' \ hit.toFinset.biUnion id).card + ∑ G ∈ hit.toFinset, G.card := by
              gcongr; exact Finset.card_biUnion_le
      have hpair_disj : ∀ {gs : List (Finset (Fin m))}, gs.Pairwise Disjoint →
          ∀ G ∈ gs, ∀ H ∈ gs, G ≠ H → Disjoint G H := by
        intro gs hpw
        induction gs with
        | nil => intro G hG; simp at hG
        | cons a t ih =>
          rw [List.pairwise_cons] at hpw
          intro G hG H hH hne
          rcases List.mem_cons.mp hG with rfl | hG'
          · rcases List.mem_cons.mp hH with rfl | hH'
            · exact absurd rfl hne
            · exact hpw.1 H hH'
          · rcases List.mem_cons.mp hH with rfl | hH'
            · exact (hpw.1 G hG').symm
            · exact ih hpw.2 G hG' H hH' hne
      have hsum_le : ∑ G ∈ hit.toFinset, G.card ≤
          l * (T' ∩ hit.toFinset.biUnion id).card := by
        have h1 : ∑ G ∈ hit.toFinset, G.card ≤ ∑ _G ∈ hit.toFinset, l :=
          Finset.sum_le_sum fun G hG =>
            hwidth 0 G (List.mem_filter.mp (List.mem_toFinset.mp hG)).1
        have h2 : hit.toFinset.card ≤ (T' ∩ hit.toFinset.biUnion id).card := by
          -- Injection `G ∈ hit.toFinset ↦ chosen q ∈ G ∩ T'`
          have hex : ∀ G ∈ hit.toFinset, ∃ q, q ∈ T' ∩ hit.toFinset.biUnion id ∧ q ∈ G := by
            intro G hG
            obtain ⟨q, hq⟩ := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hG)).2
            exact ⟨q, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq).2,
              Finset.mem_biUnion.mpr ⟨G, hG, (Finset.mem_inter.mp hq).1⟩⟩,
              (Finset.mem_inter.mp hq).1⟩
          choose f hf using hex
          refine Finset.card_le_card_of_injOn (fun G => if h : G ∈ hit.toFinset then f G h else out)
            (fun G hG => by
              have hG' : G ∈ hit.toFinset := hG
              rw [Finset.mem_coe]
              dsimp only
              rw [dite_eq_left hG']
              exact (hf G hG').1) ?_
          intro G₁ hG₁ G₂ hG₂ hfeq
          have hG₁' : G₁ ∈ hit.toFinset := hG₁
          have hG₂' : G₂ ∈ hit.toFinset := hG₂
          dsimp only at hfeq
          rw [dite_eq_left hG₁', dite_eq_left hG₂'] at hfeq
          by_contra hne
          have hdisj12 : Disjoint G₁ G₂ :=
            hpair_disj hdisj_hit G₁ (List.mem_toFinset.mp hG₁')
              G₂ (List.mem_toFinset.mp hG₂') hne
          exact Finset.disjoint_left.mp hdisj12 (hf G₁ hG₁').2 (hfeq ▸ (hf G₂ hG₂').2)
        calc ∑ G ∈ hit.toFinset, G.card
            ≤ ∑ _G ∈ hit.toFinset, l := h1
          _ = hit.toFinset.card * l := by simp
          _ = l * hit.toFinset.card := mul_comm _ _
          _ ≤ l * (T' ∩ hit.toFinset.biUnion id).card := Nat.mul_le_mul_left l h2
      have hpart : (T' \ hit.toFinset.biUnion id).card +
          (T' ∩ hit.toFinset.biUnion id).card = T'.card := by
        rw [add_comm, Finset.card_inter_add_card_sdiff]
      have hbound : T.card ≤ l * T'.card := by
        have h1 : (T' \ hit.toFinset.biUnion id).card ≤
            l * (T' \ hit.toFinset.biUnion id).card := Nat.le_mul_of_pos_left _ hl
        calc T.card
            ≤ (T' \ hit.toFinset.biUnion id).card + l * (T' ∩ hit.toFinset.biUnion id).card :=
              hstep.trans (Nat.add_le_add_left hsum_le _)
          _ ≤ l * (T' \ hit.toFinset.biUnion id).card +
              l * (T' ∩ hit.toFinset.biUnion id).card := Nat.add_le_add_right h1 _
          _ = l * ((T' \ hit.toFinset.biUnion id).card +
              (T' ∩ hit.toFinset.biUnion id).card) := (Nat.mul_add _ _ _).symm
          _ = l * T'.card := by rw [hpart]
      calc T.card ≤ l * T'.card := hbound
        _ ≤ l * l ^ d := Nat.mul_le_mul_left l hcard'
        _ = l ^ (d + 1) := by rw [pow_succ']
    -- Helper: product of `CZ` gates supported in a set `S` is supported on `S`
    have hprod_supp : ∀ (S : Finset (Fin m)) (gs : List (Finset (Fin m))),
        (∀ G ∈ gs, G ⊆ S) →
        SupportedOn S (((gs.map czUnitary).prod : unitaryGroup (Fin m →
          Bool) ℂ) : Matrix _ _ ℂ) := by
      intro S gs hgs
      induction gs with
      | nil => simpa using supportedOn_one S
      | cons G gs ih =>
        simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul]
        exact supportedOn_mul
          (supportedOn_mono (hgs G (List.mem_cons_self ..)) (supportedOn_czGate G))
          (ih fun H hH => hgs H (List.mem_cons_of_mem _ hH))
    -- Split `M = M_out * M_in` and `L = L_{Tᶜ} * L_T`
    let p : Finset (Fin m) → Bool := fun G => decide ((G ∩ T').Nonempty)
    let M_out : unitaryGroup (Fin m → Bool) ℂ :=
      ((M.gates.filter (fun G => !p G)).map czUnitary).prod
    let M_in : unitaryGroup (Fin m → Bool) ℂ := ((M.gates.filter p).map czUnitary).prod
    have hM_split : M.toUnitary = M_out * M_in := M.toUnitary_eq_mul_filter p
    have hMin_supp : SupportedOn T (M_in : Matrix _ _ ℂ) := by
      refine hprod_supp T (M.gates.filter p) fun G hG => ?_
      intro q hq
      exact Finset.mem_union_right _ ((hmem_fold _ q).mpr ⟨G, hG, hq⟩)
    have hMout_supp : SupportedOn Tᶜ (M_out : Matrix _ _ ℂ) := by
      refine hprod_supp Tᶜ (M.gates.filter (fun G => !p G)) fun G hG => ?_
      have hGmem := List.mem_filter.mp hG
      have hGdisjT' : Disjoint G T' := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        intro hne
        have hpG : p G = true := decide_eq_true hne
        simp [hpG] at hGmem
      intro q hqG
      rw [Finset.mem_compl]
      intro hqT
      rcases Finset.mem_union.mp hqT with hqT' | hqfold
      · exact Finset.disjoint_left.mp hGdisjT' hqG hqT'
      · rw [hmem_fold] at hqfold
        obtain ⟨H, hH, hqH⟩ := hqfold
        have hHmem := List.mem_filter.mp hH
        have hneGH : G ≠ H := by
          intro heq; subst heq; simp [p, hHmem.2] at hGmem
        have hdisjGH : Disjoint G H := by
          have hpair : ∀ {gs : List (Finset (Fin m))}, gs.Pairwise Disjoint →
              ∀ A ∈ gs, ∀ B ∈ gs, A ≠ B → Disjoint A B := by
            intro gs hpw
            induction gs with
            | nil => intro A hA; simp at hA
            | cons a t ih =>
              rw [List.pairwise_cons] at hpw
              intro A hA B hB hne
              rcases List.mem_cons.mp hA with rfl | hA'
              · rcases List.mem_cons.mp hB with rfl | hB'
                · exact absurd rfl hne
                · exact hpw.1 B hB'
              · rcases List.mem_cons.mp hB with rfl | hB'
                · exact (hpw.1 A hA').symm
                · exact ih hpw.2 A hA' B hB' hne
          exact hpair M.pairwise_disjoint G hGmem.1 H hHmem.1 hneGH
        exact Finset.disjoint_left.mp hdisjGH hqG hqH
    have hLTc_supp : SupportedOn Tᶜ ((L.restrict Tᶜ).toUnitary : Matrix _ _ ℂ) :=
      supportedOn_singleQubitLayer_restrict L Tᶜ
    have hLT_supp : SupportedOn T ((L.restrict T).toUnitary : Matrix _ _ ℂ) :=
      supportedOn_singleQubitLayer_restrict L T
    have hcomm1 : (M_in : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
        ((L.restrict Tᶜ).toUnitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
        ((L.restrict Tᶜ).toUnitary : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
          (M_in : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :=
      supportedOn_comm disjoint_compl_right hMin_supp hLTc_supp
    have hcomm2 : (U_L' : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
        ((M_out * (L.restrict Tᶜ).toUnitary : unitaryGroup (Fin m → Bool) ℂ) :
          Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
        ((M_out * (L.restrict Tᶜ).toUnitary : unitaryGroup (Fin m → Bool) ℂ) :
          Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
          (U_L' : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :=
      supportedOn_comm disjoint_compl_right (supportedOn_mono hT'_sub hUL')
        (supportedOn_mul hMout_supp hLTc_supp)
    have hTc_sub : Tᶜ ⊆ ({out}ᶜ : Finset (Fin m)) :=
      Finset.compl_subset_compl.mpr (Finset.singleton_subset_iff.mpr (hT'_sub hout))
    let V : unitaryGroup (Fin m → Bool) ℂ := V' * (M_out * (L.restrict Tᶜ).toUnitary)
    let U_L : unitaryGroup (Fin m → Bool) ℂ := U_L' * (M_in * (L.restrict T).toUnitary)
    refine ⟨T, V, U_L, hT'_sub hout, hcard_T,
      supportedOn_mul hV' (supportedOn_mono hTc_sub (supportedOn_mul hMout_supp hLTc_supp)),
      supportedOn_mul (supportedOn_mono hT'_sub hUL') (supportedOn_mul hMin_supp hLT_supp), ?_⟩
    apply Subtype.ext
    change (C.tail.unitary * M.toUnitary * L.toUnitary : unitaryGroup _ ℂ).1 =
      (V * U_L : unitaryGroup _ ℂ).1
    rw [hfac, hM_split, ← L.mul_restrict_compl T]
    simp only [V, U_L, Submonoid.coe_mul, Matrix.mul_assoc]
    have h1 : M_in.1 * ((L.restrict Tᶜ).toUnitary.1 * (L.restrict T).toUnitary.1) =
        (L.restrict Tᶜ).toUnitary.1 * (M_in.1 * (L.restrict T).toUnitary.1) := by
      rw [← Matrix.mul_assoc, hcomm1, Matrix.mul_assoc]
    rw [h1]
    have h2 : U_L'.1 * (M_out.1 * ((L.restrict Tᶜ).toUnitary.1 *
          (M_in.1 * (L.restrict T).toUnitary.1))) =
        (M_out.1 * (L.restrict Tᶜ).toUnitary.1) *
          (U_L'.1 * (M_in.1 * (L.restrict T).toUnitary.1)) := by
      calc U_L'.1 * (M_out.1 * ((L.restrict Tᶜ).toUnitary.1 *
              (M_in.1 * (L.restrict T).toUnitary.1)))
          = (U_L'.1 * (M_out * (L.restrict Tᶜ).toUnitary).1) *
              (M_in.1 * (L.restrict T).toUnitary.1) := by
            simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        _ = ((M_out * (L.restrict Tᶜ).toUnitary).1 * U_L'.1) *
              (M_in.1 * (L.restrict T).toUnitary.1) := by rw [hcomm2]
        _ = _ := by simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    rw [h2]
    simp only [Matrix.mul_assoc]

/-- **Lemma 13 (`lem:weight_conc_small_gates`)**: if a depth-`d` `QAC` circuit `C` on `n + a`
qubits has every `CZ` gate acting on at most `l` qubits (`l ≥ 1`, and in particular `l ≥ 2`),
then `W^{> l^d + 1}[Φ_{C, ψ}] = 0`. -/
theorem pauliWeightGt_qac_small_gates_eq_zero {n a d l : ℕ} (h : 1 ≤ n + a) (hl : 1 ≤ l)
    (C : QACCircuit (n + a) d) (hwidth : ∀ (j : Fin d), ∀ G ∈ (C.czLayers j).gates, G.card ≤ l)
    {ψ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hψ : Cslib.Quantum.IsDensityMatrix ψ) :
    pauliWeightGt (l ^ d + 1) (unitaryChoiRep h C.unitary hψ) = 0 := by
  let out : Fin (n + a) := ⟨n + a - 1, by omega⟩
  obtain ⟨T, V, U_L, hout, hcard, hV, hUL, hfac⟩ := qac_lightcone_factorization h hl C hwidth
  -- Step 1: `V` is supported on `{out}ᶜ`, so tracing out `{out}ᶜ` eliminates `V`!
  have hchan_eq : ∀ ρ, unitaryChannel h C.unitary hψ ρ = unitaryChannel h U_L hψ ρ := by
    intro ρ
    obtain ⟨A, hA⟩ := hV
    -- `V` reindexed by `lastQubitSplitEquiv h` is `V₀ ⊗ₖ 1` where `V₀` is unitary!
    let e := lastQubitSplitEquiv h
    -- Build the bijection `{i : Fin (n+a) // i ∈ {out}ᶜ} ≃ Fin (n+a-1)`
    let eIn : Fin (n + a - 1) ≃ {i : Fin (n + a) // i ∈ ({out}ᶜ : Finset (Fin (n + a)))} :=
      ⟨fun i => ⟨(finCongr (by omega : n + a - 1 + 1 = n + a)) (Fin.castAdd 1 i), by
          rw [Finset.mem_compl, Finset.mem_singleton]
          intro heq
          have hv : i.val = n + a - 1 := by
            simpa [out] using congrArg Fin.val heq
          have := i.isLt
          omega⟩,
       fun ⟨i, hi⟩ => ⟨i.val, by
          have : i ≠ out := by simpa using hi
          have hv : i.val ≠ n + a - 1 := fun hval => this (Fin.ext hval)
          omega⟩,
       fun i => by apply Fin.ext; simp,
       fun ⟨i, hi⟩ => by apply Subtype.ext; apply Fin.ext; simp⟩
    let V₀ : Matrix (Fin (n + a - 1) → Bool) (Fin (n + a - 1) → Bool) ℂ :=
      A.submatrix (fun u => u ∘ eIn.symm) (fun u => u ∘ eIn.symm)
    have hV_sub : (V : Matrix _ _ ℂ).submatrix e.symm e.symm =
        V₀ ⊗ₖ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      ext ⟨u, b⟩ ⟨u', b'⟩
      simp only [Matrix.submatrix_apply, hA, Matrix.kroneckerMap_apply, Matrix.one_apply,
        subsetSplitEquiv_apply_fst, subsetSplitEquiv_apply_snd, V₀]
      have h1 : (fun i : {i // i ∈ ({out}ᶜ : Finset _)} => e.symm (u, b) i.1) = u ∘ eIn.symm := by
        ext ⟨i, hi⟩
        have hne : i.val ≠ n + a - 1 := fun hval => (by simpa using hi : i ≠ out) (Fin.ext hval)
        have hcast : i = (finCongr (by omega : n + a - 1 + 1 = n + a))
            (Fin.castAdd 1 ⟨i.val, by omega⟩) := by apply Fin.ext; simp
        change e.symm (u, b) i = u (eIn.symm ⟨i, hi⟩)
        conv_lhs => rw [hcast]
        have h0 := congrFun (congrArg Prod.fst (e.apply_symm_apply (u, b))) ⟨i.val, by omega⟩
        rw [lastQubitSplitEquiv_apply_fst] at h0
        exact h0
      have h1' : (fun i : {i // i ∈ ({out}ᶜ : Finset _)} => e.symm (u', b') i.1) =
          u' ∘ eIn.symm := by
        ext ⟨i, hi⟩
        have hne : i.val ≠ n + a - 1 := fun hval => (by simpa using hi : i ≠ out) (Fin.ext hval)
        have hcast : i = (finCongr (by omega : n + a - 1 + 1 = n + a))
            (Fin.castAdd 1 ⟨i.val, by omega⟩) := by apply Fin.ext; simp
        change e.symm (u', b') i = u' (eIn.symm ⟨i, hi⟩)
        conv_lhs => rw [hcast]
        have h0 := congrFun (congrArg Prod.fst (e.apply_symm_apply (u', b'))) ⟨i.val, by omega⟩
        rw [lastQubitSplitEquiv_apply_fst] at h0
        exact h0
      have h2 : (fun i : {i // i ∉ ({out}ᶜ : Finset _)} => e.symm (u, b) i.1) =
          (fun i : {i // i ∉ ({out}ᶜ : Finset _)} => e.symm (u', b') i.1) ↔ b = b' := by
        constructor
        · intro heq
          ext j; fin_cases j
          have hmem : out ∉ ({out}ᶜ : Finset (Fin (n + a))) := by simp
          have h : e.symm (u, b) out = e.symm (u', b') out := congrFun heq ⟨out, hmem⟩
          have hcast : out = (finCongr (by omega : n + a - 1 + 1 = n + a))
              (Fin.natAdd (n + a - 1) 0) := by apply Fin.ext; simp [out]
          rw [hcast] at h
          have hb1 := congrFun (congrArg Prod.snd (e.apply_symm_apply (u, b))) 0
          have hb2 := congrFun (congrArg Prod.snd (e.apply_symm_apply (u', b'))) 0
          simp only [e, lastQubitSplitEquiv_apply_snd] at hb1 hb2
          exact hb1.symm.trans (h.trans hb2)
        · rintro rfl
          ext ⟨i, hi⟩
          have hi' : i = out := by simpa using hi
          subst hi'
          have hcast : out = (finCongr (by omega : n + a - 1 + 1 = n + a))
              (Fin.natAdd (n + a - 1) 0) := by apply Fin.ext; simp [out]
          change e.symm (u, b) out = e.symm (u', b) out
          rw [hcast]
          have hb1 := congrFun (congrArg Prod.snd (e.apply_symm_apply (u, b))) 0
          have hb2 := congrFun (congrArg Prod.snd (e.apply_symm_apply (u', b))) 0
          simp only [e, lastQubitSplitEquiv_apply_snd] at hb1 hb2
          exact hb1.trans hb2.symm
      rw [h1, h1', if_congr h2 rfl rfl]
    have hV₀_unit : V₀ ∈ unitaryGroup (Fin (n + a - 1) → Bool) ℂ := by
      have hVu : (V : Matrix _ _ ℂ).submatrix e.symm e.symm ∈ unitaryGroup _ ℂ :=
        submatrix_equiv_mem_unitary.mpr V.2
      rw [hV_sub, mem_unitaryGroup_iff'] at hVu
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      rw [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← mul_kronecker_mul, Matrix.mul_one] at hVu
      ext u u'
      have h0 := congrFun (congrFun hVu (u, fun _ => false)) (u', fun _ => false)
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h0
    -- Now apply `Cslib.Quantum.partialTraceLeft_conj_unitary`!
    rw [hfac]
    simp only [unitaryChannel_apply, Submonoid.coe_mul]
    have hconj : ((V : Matrix _ _ ℂ) * (U_L : Matrix _ _ ℂ) * qubitKron ρ ψ *
        ((V : Matrix _ _ ℂ) * (U_L : Matrix _ _ ℂ))ᴴ).submatrix e.symm e.symm =
        (V₀ ⊗ₖ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) *
          (((U_L : Matrix _ _ ℂ) * qubitKron ρ ψ * (U_L : Matrix _ _ ℂ)ᴴ).submatrix e.symm e.symm) *
        (V₀ ⊗ₖ (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))ᴴ := by
      have hassoc : (V : Matrix _ _ ℂ) * (U_L : Matrix _ _ ℂ) * qubitKron ρ ψ *
          ((V : Matrix _ _ ℂ) * (U_L : Matrix _ _ ℂ))ᴴ =
          (V : Matrix _ _ ℂ) * ((U_L : Matrix _ _ ℂ) * qubitKron ρ ψ * (U_L : Matrix _ _ ℂ)ᴴ) *
            (V : Matrix _ _ ℂ)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hassoc, ← submatrix_mul_equiv (e₂ := e.symm), ← submatrix_mul_equiv (e₂ := e.symm),
        hV_sub, ← Matrix.conjTranspose_submatrix, hV_sub]
    rw [hconj, Cslib.Quantum.partialTraceLeft_conj_unitary hV₀_unit]
  -- Step 2: `U_L` is supported on `T`, so any `P` with `P.degree > l ^ d + 1` has `pauliCoeff = 0`!
  rw [pauliWeightGt_eq_sum]
  refine Finset.sum_eq_zero fun P hP => ?_
  have hdeg : l ^ d + 1 < P.degree := (Finset.mem_filter.mp hP).2
  have hzero : pauliCoeff (unitaryChoiRep h C.unitary hψ) P = 0 := by
    have hchoi : unitaryChoiRep h C.unitary hψ = unitaryChoiRep h U_L hψ := by
      ext z w
      simp only [unitaryChoiRep_eq_choiRep, choiRep_apply]
      exact congrFun (congrFun (hchan_eq _) _) _
    rw [hchoi]
    set P_in := (pauliAddEquiv n 1 P).1
    set P_out := (pauliAddEquiv n 1 P).2
    have hPeq : P = pauliConcat P_in P_out := by
      rw [← pauliAddEquiv_symm_apply]
      exact ((pauliAddEquiv n 1).symm_apply_apply P).symm
    have hdegP : P.degree = P_in.degree + P_out.degree := by
      simpa [pauliConcat_degree] using congrArg PauliString.degree hPeq
    have hPout : P_out.degree ≤ 1 := by
      rw [PauliString.degree_eq_card_supp]
      have := (PauliString.supp P_out).card_le_univ
      simpa using this
    have hPin_gt : T.card < P_in.degree := by omega
    have hex : ∃ j : Fin n, P_in j ≠ .I ∧ Fin.castAdd a j ∉ T := by
      by_contra hall
      push Not at hall
      have hsub : (P_in.supp.map (Fin.castAddEmb a)) ⊆ T := by
        intro q hq
        simp only [Finset.mem_map, Fin.castAddEmb_apply, PauliString.mem_supp_iff] at hq
        obtain ⟨j, hj, rfl⟩ := hq
        exact hall j hj
      have := Finset.card_le_card hsub
      rw [Finset.card_map, ← PauliString.degree_eq_card_supp] at this
      omega
    obtain ⟨j, hjI, hjT⟩ := hex
    -- `U_L` acts trivially on `j_m = Fin.castAdd a j ∉ T` and `j_m ≠ out` (since `out ∈ T`)!
    let j_m : Fin (n + a) := Fin.castAdd a j
    have hj_ne_out : j_m ≠ out := fun heq => hjT (by change j_m ∈ T; rw [heq]; exact hout)
    obtain ⟨A_L, hUL_apply⟩ := supportedOn_apply hUL
    -- Show `E_{U_L, ψ}(single x x' 1) = 0` when `x j ≠ x' j`, and is independent of `x j` when `x j
    -- = x' j`!
    have hE_flip : ∀ (x x' : Fin n → Bool),
        unitaryChannel h U_L hψ (Matrix.single x x' 1) =
          if x j = x' j then
            unitaryChannel h U_L hψ
              (Matrix.single (Function.update x j false) (Function.update x' j false) 1)
          else 0 := by
      intro x x'
      let e := lastQubitSplitEquiv h
      -- Index `j_out : Fin (n + a - 1)` corresponding to `j_m ≠ out`
      have hj_lt : j_m.val < n + a - 1 := by
        have h1 : j_m.val ≠ n + a - 1 := fun hv => hj_ne_out (Fin.ext hv)
        omega
      let j_out : Fin (n + a - 1) := ⟨j_m.val, hj_lt⟩
      have he_j : ∀ (u : Fin (n + a - 1) → Bool) (b : Fin 1 → Bool),
          e.symm (u, b) j_m = u j_out := by
        intro u b
        have hcast : j_m = (finCongr (by omega : n + a - 1 + 1 = n + a)) (Fin.castAdd 1 j_out) := by
          apply Fin.ext; simp [j_out]
        conv_lhs => rw [hcast]
        have h1 := congrFun (congrArg Prod.fst (e.apply_symm_apply (u, b))) j_out
        rw [lastQubitSplitEquiv_apply_fst] at h1
        exact h1
      have he_update : ∀ (u : Fin (n + a - 1) → Bool) (b : Fin 1 → Bool) (c : Bool),
          e.symm (Function.update u j_out c, b) = Function.update (e.symm (u, b)) j_m c := by
        intro u b c
        apply e.injective
        ext
        · rename_i i
          simp only [e, Equiv.apply_symm_apply, lastQubitSplitEquiv_apply_fst]
          by_cases hik : i = j_out
          · subst hik
            have hcast : finCongr (by omega : n + a - 1 + 1 = n + a) (Fin.castAdd 1 j_out) =
                j_m := by
              apply Fin.ext; simp [j_out]
            simp [hcast]
          · have hne : finCongr (by omega : n + a - 1 + 1 = n + a) (Fin.castAdd 1 i) ≠ j_m := by
              intro heq; apply hik; apply Fin.ext
              have := congrArg Fin.val heq; simpa [j_out] using this
            have h1 := congrFun (congrArg Prod.fst (e.apply_symm_apply (u, b))) i
            rw [lastQubitSplitEquiv_apply_fst] at h1
            rw [Function.update_of_ne hne, Function.update_of_ne hik, h1]
        · rename_i k
          simp only [e, Equiv.apply_symm_apply, lastQubitSplitEquiv_apply_snd]
          have hne : finCongr (by omega : n + a - 1 + 1 = n + a)
              (Fin.natAdd (n + a - 1) k) ≠ j_m := by
            intro heq
            have hv : n + a - 1 + k.val = j_m.val := by
              simpa using congrArg Fin.val heq
            omega
          have h1 := congrFun (congrArg Prod.snd (e.apply_symm_apply (u, b))) k
          rw [lastQubitSplitEquiv_apply_snd] at h1
          rw [Function.update_of_ne hne, h1]
      ext b b'
      -- Each `U_L (e.symm (u, b)) z` vanishes unless `z j_m = u j_out`, and `single x x' 1`
      -- vanishes
      -- unless `z_in = x` and `w_in = x'`.
      have hterm_eq (u : Fin (n + a - 1) → Bool) (z w : Fin (n + a) → Bool) :
          (A_L (fun i => e.symm (u, b) i.1) (fun i => z i.1) *
            (if (fun i : {i // i ∉ T} => e.symm (u, b) i.1) = (fun i => z i.1) then 1 else 0)) *
          ((if (finAddEquiv n a z).1 = x ∧ (finAddEquiv n a w).1 = x' then (1 : ℂ) else 0) *
            ψ (finAddEquiv n a z).2 (finAddEquiv n a w).2) *
          star (A_L (fun i => e.symm (u, b') i.1) (fun i => w i.1) *
            (if (fun i : {i // i ∉ T} => e.symm (u, b') i.1) = (fun i => w i.1) then 1 else 0)) =
          if u j_out = x j ∧ x j = x' j then
            (A_L (fun i => e.symm (u, b) i.1) (fun i => z i.1) *
              (if (fun i : {i // i ∉ T} => e.symm (u, b) i.1) = (fun i => z i.1) then 1 else 0)) *
            ((if (finAddEquiv n a z).1 = x ∧ (finAddEquiv n a w).1 = x' then (1 : ℂ) else 0) *
              ψ (finAddEquiv n a z).2 (finAddEquiv n a w).2) *
            star (A_L (fun i => e.symm (u, b') i.1) (fun i => w i.1) *
              (if (fun i : {i // i ∉ T} => e.symm (u, b') i.1) = (fun i => w i.1) then 1 else 0))
          else 0 := by
        by_cases hcond : u j_out = x j ∧ x j = x' j
        · rw [ite_eq_left hcond]
        · rw [ite_eq_right hcond]
          by_cases h1 : (fun i : {i // i ∉ T} => e.symm (u, b) i.1) = (fun i => z i.1)
          · by_cases h2 : (fun i : {i // i ∉ T} => e.symm (u, b') i.1) = (fun i => w i.1)
            · by_cases h3 : (finAddEquiv n a z).1 = x ∧ (finAddEquiv n a w).1 = x'
              · exfalso; apply hcond
                have hz : z j_m = u j_out := by
                  have := congrFun h1 ⟨j_m, hjT⟩; rw [he_j] at this; exact this.symm
                have hw : w j_m = u j_out := by
                  have := congrFun h2 ⟨j_m, hjT⟩; rw [he_j] at this; exact this.symm
                have hzx : z j_m = x j := by simpa [j_m] using congrFun h3.1 j
                have hwx : w j_m = x' j := by simpa [j_m] using congrFun h3.2 j
                exact ⟨hz.symm.trans hzx, hzx.symm.trans (hz.trans (hw.symm.trans hwx))⟩
              · simp [h3]
            · simp [h2]
          · simp [h1]
      by_cases hxx' : x j = x' j
      · rw [ite_eq_left hxx']
        simp only [unitaryChannel_apply, Cslib.Quantum.partialTraceLeft_apply,
          Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, qubitKron_apply,
          Matrix.single_apply, hUL_apply]
        -- Reindex `u, z, w` by flipping coordinate `j_out / j_m` to `false` when `x j = true`!
        let f_u : (Fin (n + a - 1) → Bool) ≃ (Fin (n + a - 1) → Bool) :=
          Equiv.addRight (Pi.single j_out (x j))
        let f_z : (Fin (n + a) → Bool) ≃ (Fin (n + a) → Bool) :=
          Equiv.addRight (Pi.single j_m (x j))
        have hfz_T (v : Fin (n + a) → Bool) (i : {i : Fin (n + a) // i ∈ T}) :
            f_z v i.1 = v i.1 := by
          have hne : i.1 ≠ j_m := fun heq => hjT (by change j_m ∈ T; rw [← heq]; exact i.2)
          simp [f_z, hne]
        have hfu_T (v : Fin (n + a - 1) → Bool) (c : Fin 1 → Bool)
            (i : {i : Fin (n + a) // i ∈ T}) :
            (lastQubitSplitEquiv h).symm (f_u v, c) i.1 =
              (lastQubitSplitEquiv h).symm (v, c) i.1 := by
          have hfu' : f_u v = Function.update v j_out (v j_out ^^ x j) := by
            ext k; by_cases hk : k = j_out <;> simp [f_u, hk, Bool.add_eq_xor]
          change e.symm (f_u v, c) i.1 = e.symm (v, c) i.1
          rw [hfu', he_update]
          have hne : i.1 ≠ j_m := fun heq => hjT (by change j_m ∈ T; rw [← heq]; exact i.2)
          simp [hne]
        have hfu_off (v : Fin (n + a - 1) → Bool) (c : Fin 1 → Bool) (z' : Fin (n + a) → Bool) :
            ((fun i : {i // i ∉ T} => (lastQubitSplitEquiv h).symm (f_u v, c) i.1) =
              (fun i => f_z z' i.1)) ↔
            ((fun i : {i // i ∉ T} => (lastQubitSplitEquiv h).symm (v, c) i.1) =
              (fun i => z' i.1)) := by
          have hfu' : f_u v = Function.update v j_out (v j_out ^^ x j) := by
            ext k; by_cases hk : k = j_out <;> simp [f_u, hk, Bool.add_eq_xor]
          change ((fun i : {i // i ∉ T} => e.symm (f_u v, c) i.1) = _) ↔
            ((fun i : {i // i ∉ T} => e.symm (v, c) i.1) = _)
          rw [hfu', he_update]
          simp only [funext_iff, Subtype.forall]
          refine forall₂_congr fun i _ => ?_
          by_cases hi : i = j_m
          · subst hi; simp [f_z, he_j, Bool.add_eq_xor]
          · simp [f_z, hi]
        have hfz_in (v : Fin (n + a) → Bool) (y : Fin n → Bool) :
            (y = (finAddEquiv n a (f_z v)).1) ↔
              (Function.update y j (y j ^^ x j) = (finAddEquiv n a v).1) := by
          simp only [funext_iff, finAddEquiv_apply_fst]
          refine forall_congr' fun k => ?_
          by_cases hk : k = j
          · subst hk
            rw [Function.update_self]
            have hfz : f_z v (Fin.castAdd a k) = (v (Fin.castAdd a k) ^^ x k) := by
              simp [f_z, j_m, Bool.add_eq_xor]
            rw [hfz]
            cases v (Fin.castAdd a k) <;> cases y k <;> cases x k <;> decide
          · have hne : Fin.castAdd a k ≠ j_m := fun heq =>
              hk (Fin.ext (by simpa [j_m] using congrArg Fin.val heq))
            simp [f_z, hne, hk]
        have hfz_aux (v : Fin (n + a) → Bool) :
            (finAddEquiv n a (f_z v)).2 = (finAddEquiv n a v).2 := by
          ext k
          have hne : Fin.natAdd n k ≠ j_m := by
            intro heq; have :=
              congrArg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd, j_m] at this; omega
          simp [f_z, hne]
        have hupd_x : Function.update x j (x j ^^ x j) = Function.update x j false := by
          simp
        have hupd_x' : Function.update x' j (x' j ^^ x j) = Function.update x' j false := by
          rw [← hxx']; simp
        rw [← f_u.sum_comp]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← f_z.sum_comp]
        refine Finset.sum_congr rfl fun w _ => ?_
        congr 1
        · rw [← f_z.sum_comp]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [hfu_T, hfz_T, hfu_off, hfz_in, hfz_aux, hupd_x, hupd_x']
        · simp only [hfu_T, hfz_T, hfu_off]
      · rw [ite_eq_right hxx', Matrix.zero_apply]
        simp only [unitaryChannel_apply, Cslib.Quantum.partialTraceLeft_apply,
          Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, qubitKron_apply,
          Matrix.single_apply, hUL_apply]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun z _ => ?_
        have h1 : (x = (finAddEquiv n a z).1 ∧ x' = (finAddEquiv n a w).1) ↔
            ((finAddEquiv n a z).1 = x ∧ (finAddEquiv n a w).1 = x') := by
          simp only [eq_comm]
        rw [if_congr h1 rfl rfl]
        exact (hterm_eq u z w).trans (ite_eq_right (fun hc => hxx' hc.2))
    -- Now compute `pauliCoeff (unitaryChoiRep h U_L hψ) P = 0` from `hE_flip`!
    rw [pauliCoeff_eq_trace, hPeq]
    have htr_zero : ((pauliConcat P_in P_out).toMatrix * unitaryChoiRep h U_L hψ).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← qubitKron_pauliString,
        qubitKron_apply, unitaryChoiRep_eq_choiRep, choiRep_apply]
      rw [← (finAddEquiv n 1).symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      conv_lhs =>
        arg 2; ext x; arg 2; ext b
        rw [← (finAddEquiv n 1).symm.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
      -- Pull `x, x'` outermost and sum over `x j`!
      have hpull :
          (∑ x : Fin n → Bool, ∑ b : Fin 1 → Bool, ∑ x' : Fin n → Bool, ∑ b' : Fin 1 → Bool,
            P_in.toMatrix x x' * P_out.toMatrix b b' *
              unitaryChannel h U_L hψ (Matrix.single x' x 1) b' b) =
          ∑ x : Fin n → Bool, ∑ x' : Fin n → Bool,
            P_in.toMatrix x x' *
              ∑ b : Fin 1 → Bool, ∑ b' : Fin 1 → Bool,
                P_out.toMatrix b b' * unitaryChannel h U_L hψ (Matrix.single x' x 1) b' b := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => by ring
      rw [hpull]
      -- Factor out the sum over coordinate `j`!
      let ej : (Fin n → Bool) ≃ Bool × ({k : Fin n // k ≠ j} → Bool) :=
        Equiv.piEquivPiSubtypeProd (fun k : Fin n => k = j) (fun _ => Bool) |>.trans
          (Equiv.prodCongr (Equiv.funUnique {k : Fin n // k = j} Bool) (Equiv.refl _))
      have hej_j (y : Bool × ({k : Fin n // k ≠ j} → Bool)) : ej.symm y j = y.1 := by
        simp [ej, Equiv.funUnique]
      have hej_ne (y : Bool × ({k : Fin n // k ≠ j} → Bool)) (k : Fin n) (hk : k ≠ j) :
          ej.symm y k = y.2 ⟨k, hk⟩ := by
        have h := congrFun (congrArg Prod.snd (ej.apply_symm_apply y)) ⟨k, hk⟩
        simp only [ej, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          Equiv.piEquivPiSubtypeProd_apply] at h
        exact h
      have hupd_ej (c : Bool) (r : {k : Fin n // k ≠ j} → Bool) :
          Function.update (ej.symm (c, r)) j false = ej.symm (false, r) := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [hej_j]
        · simp [hk, hej_ne]
      rw [← ej.symm.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun r _ => ?_
      conv_lhs =>
        arg 2; ext c
        rw [← ej.symm.sum_comp, Fintype.sum_prod_type_right]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r' _ => ?_
      -- Collapse `c' = c` using `hE_flip`, then pull out `∑ c : Bool, (P_in j).toMatrix c c = 0`!
      have hterm (c c' : Bool) :
          P_in.toMatrix (ej.symm (c, r)) (ej.symm (c', r')) *
            (∑ b : Fin 1 → Bool, ∑ b' : Fin 1 → Bool,
              P_out.toMatrix b b' *
                unitaryChannel h U_L hψ
                  (Matrix.single (ej.symm (c', r')) (ej.symm (c, r)) 1) b' b) =
          if c' = c then
            ((P_in j).toMatrix c c *
              ∏ k : {k : Fin n // k ≠ j}, (P_in k.1).toMatrix (r k) (r' k)) *
            (∑ b : Fin 1 → Bool, ∑ b' : Fin 1 → Bool,
              P_out.toMatrix b b' *
                unitaryChannel h U_L hψ
                  (Matrix.single (ej.symm (false, r')) (ej.symm (false, r)) 1) b' b)
          else 0 := by
        rw [hE_flip, hej_j, hej_j, hupd_ej, hupd_ej]
        by_cases hc : c' = c
        · subst hc
          rw [ite_eq_left rfl, ite_eq_left rfl]
          congr 1
          rw [PauliString.toMatrix_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            hej_j, hej_j]
          congr 1
          refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ heq => congrArg Subtype.val heq)
            (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
            (fun k hk => by rw [hej_ne _ _ (Finset.mem_erase.mp hk).1,
              hej_ne _ _ (Finset.mem_erase.mp hk).1])
        · simp [hc]
      simp_rw [hterm]
      have hcollapse (c : Bool) :
          (∑ c' : Bool, if c' = c then
            ((P_in j).toMatrix c c *
              ∏ k : {k : Fin n // k ≠ j}, (P_in k.1).toMatrix (r k) (r' k)) *
            (∑ b : Fin 1 → Bool, ∑ b' : Fin 1 → Bool,
              P_out.toMatrix b b' *
                unitaryChannel h U_L hψ
                  (Matrix.single (ej.symm (false, r')) (ej.symm (false, r)) 1) b' b)
          else 0) =
          ((P_in j).toMatrix c c *
            ∏ k : {k : Fin n // k ≠ j}, (P_in k.1).toMatrix (r k) (r' k)) *
          (∑ b : Fin 1 → Bool, ∑ b' : Fin 1 → Bool,
            P_out.toMatrix b b' *
              unitaryChannel h U_L hψ
                (Matrix.single (ej.symm (false, r')) (ej.symm (false, r)) 1) b' b) := by
        simp
      simp_rw [hcollapse, ← Finset.sum_mul]
      have htrP : ∑ c : Bool, (P_in j).toMatrix c c = 0 := by
        have := SinglePauli.trace_toMatrix (P_in j)
        rw [ite_eq_right hjI] at this
        simpa [Matrix.trace, Matrix.diag_apply] using this
      rw [htrP, zero_mul, zero_mul]
    rw [htr_zero, mul_zero]
  simp [hzero]

end Papers.arxiv_2311_09631
