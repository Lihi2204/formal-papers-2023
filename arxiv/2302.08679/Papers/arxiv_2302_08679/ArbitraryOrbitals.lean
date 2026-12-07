module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08679.PauliExpansion
public import Papers.arxiv_2302_08679.PauliGroups

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# General Jordan–Wigner Expansion for Arbitrary Disjoint Orbital Tuples (Section 2.2)

This module generalizes the rank-`n` Jordan–Wigner Pauli expansion from Hartree–Fock ordered
active orbitals (`occOfActive`, `virOfActive`) to **arbitrary** injective, mutually disjoint
occupied and virtual orbital tuples `occ vir : Fin n → Fin N` (`arXiv:2302.08679`, `main.tex`,
lines 159–179, 477).

## Main definitions

* `Papers.arxiv_2302_08679.activeOrbitalSet`, `activeOfOccVir`: canonical strictly increasing
  enumeration `Fin (2 * n) → Fin N` of `Set.range occ ∪ Set.range vir`.
* `Papers.arxiv_2302_08679.isOccMask`: Boolean mask indicating which sorted active orbitals belong
  to `occ`.
* `Papers.arxiv_2302_08679.rankNXYSignGen`, `rankNIZSignGen`: general signed Pauli-string weights
  for arbitrary occupied/virtual indicator `isOcc : Fin (2 * n) → Bool`.
* `Papers.arxiv_2302_08679.occVirPhaseBool`, `occVirPhaseSign`: exact fermionic reordering +
  Jordan–Wigner `Z`-parity phase sign `±1` for `(occ, vir)`.

## Main results

* `Papers.arxiv_2302_08679.jwRankN_generator_eq_sum_of_disjoint`: exact `2^(2n-1)`-term `XY`
  Pauli sum for `(jwCAR N).uccGenerator occ vir` for arbitrary disjoint injective `occ, vir`.
* `Papers.arxiv_2302_08679.jwRankN_projector_eq_sum_of_disjoint`: exact `2^(2n-1)`-term `IZ`
  Pauli sum for `(jwCAR N).uccProjector occ vir` for arbitrary disjoint injective `occ, vir`.
* `Papers.arxiv_2302_08679.jwRankN_uccFactor_eq_sum_of_disjoint`: exact `2^(2n)`-term
  Jordan–Wigner expansion of `exp(θ (A - A†))` for arbitrary disjoint injective `occ, vir`.
* `Papers.arxiv_2302_08679.rankNIZSignGen_adjacentZDiff`, `rankNXYSignGen_flip0`: telescoping
  adjacent-boundary parity identities enabling zero-CNOT-overhead `Select(U)` circuits for
  arbitrary `isOcc`.
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix
open Cslib.Quantum (pauliY)
open PaperLib.QuantumInformation
  (piKronecker piKronecker_apply piKronecker_one piKronecker_mul)

/-! ### 1. Canonical active-orbital sorting and occupied mask -/

/-- Set of `2n` active spin-orbitals spanned by `occ` and `vir`. -/
def activeOrbitalSet {N n : ℕ} (occ vir : Fin n → Fin N) : Finset (Fin N) :=
  Finset.univ.image occ ∪ Finset.univ.image vir

/-- Membership characterization for `activeOrbitalSet`. -/
theorem mem_activeOrbitalSet_iff {N n : ℕ} (occ vir : Fin n → Fin N) (m : Fin N) :
    m ∈ activeOrbitalSet occ vir ↔ (∃ p : Fin n, occ p = m) ∨ (∃ q : Fin n, vir q = m) := by
  simp [activeOrbitalSet]

/-- For injective, mutually disjoint `occ` and `vir`, `activeOrbitalSet occ vir` has size `2n`. -/
theorem activeOrbitalSet_card {N n : ℕ} {occ vir : Fin n → Fin N}
    (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) :
    (activeOrbitalSet occ vir).card = 2 * n := by
  have hdisj_fs : Disjoint (Finset.univ.image occ) (Finset.univ.image vir) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_image] at hm1 hm2
    obtain ⟨p, _, rfl⟩ := hm1
    obtain ⟨q, _, hq⟩ := hm2
    exact hdisj p q hq.symm
  rw [activeOrbitalSet, Finset.card_union_of_disjoint hdisj_fs,
    Finset.card_image_of_injective _ hocc, Finset.card_image_of_injective _ hvir,
    Finset.card_univ, Fintype.card_fin, two_mul]

/-- Canonical strictly increasing enumeration of `Set.range occ ∪ Set.range vir`. -/
noncomputable def activeOfOccVir {N n : ℕ} {occ vir : Fin n → Fin N}
    (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) : Fin (2 * n) → Fin N :=
  fun t ↦ ((activeOrbitalSet occ vir).orderIsoOfFin (activeOrbitalSet_card hocc hvir hdisj) t).1

/-- `activeOfOccVir` is strictly monotone. -/
theorem activeOfOccVir_strictMono {N n : ℕ} {occ vir : Fin n → Fin N}
    (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) :
    StrictMono (activeOfOccVir hocc hvir hdisj) := by
  intro a b hab
  exact (activeOrbitalSet occ vir).orderIsoOfFin (activeOrbitalSet_card hocc hvir hdisj)
    |>.strictMono hab

/-- Every value of `activeOfOccVir` lies in `activeOrbitalSet occ vir`. -/
theorem activeOfOccVir_mem {N n : ℕ} {occ vir : Fin n → Fin N}
    (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) (t : Fin (2 * n)) :
    activeOfOccVir hocc hvir hdisj t ∈ activeOrbitalSet occ vir :=
  ((activeOrbitalSet occ vir).orderIsoOfFin (activeOrbitalSet_card hocc hvir hdisj) t).2

/-- Membership characterization for `activeOfOccVir`. -/
theorem mem_range_activeOfOccVir_iff {N n : ℕ} {occ vir : Fin n → Fin N}
    (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) (m : Fin N) :
    (∃ t : Fin (2 * n), activeOfOccVir hocc hvir hdisj t = m) ↔
      m ∈ activeOrbitalSet occ vir := by
  constructor
  · rintro ⟨t, rfl⟩; exact activeOfOccVir_mem hocc hvir hdisj t
  · intro hm
    let iso := (activeOrbitalSet occ vir).orderIsoOfFin (activeOrbitalSet_card hocc hvir hdisj)
    refine ⟨iso.symm ⟨m, hm⟩, ?_⟩
    exact congrArg Subtype.val (iso.apply_symm_apply ⟨m, hm⟩)

/-- Boolean mask recording whether `active t` is an occupied orbital in `occ`. -/
def isOccMask {N n : ℕ} (occ : Fin n → Fin N) (active : Fin (2 * n) → Fin N) :
    Fin (2 * n) → Bool :=
  fun t ↦ decide (∃ r : Fin n, occ r = active t)

/-- Evaluation of `isOccMask`. -/
theorem isOccMask_apply {N n : ℕ} (occ : Fin n → Fin N) (active : Fin (2 * n) → Fin N)
    (t : Fin (2 * n)) :
    isOccMask occ active t = decide (∃ r : Fin n, occ r = active t) := by rfl

/-- Generalized `XY` sign `(-1)^((|y| - 1)/2 + |y_vir|)` for arbitrary occupied mask `isOcc`. -/
def rankNXYSignGen {n : ℕ} (isOcc : Fin (2 * n) → Bool) (yBits : Fin (2 * n) → Bool) : ℂ :=
  (-1 : ℂ) ^ ((boolWeight yBits - 1) / 2 +
    boolWeight (fun t : Fin (2 * n) ↦ yBits t && !isOcc t))

/-- Generalized `IZ` sign `(-1)^(|z_occ|)` for arbitrary occupied mask `isOcc`. -/
def rankNIZSignGen {n : ℕ} (isOcc : Fin (2 * n) → Bool) (zBits : Fin (2 * n) → Bool) : ℂ :=
  (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ zBits t && isOcc t)

/-- Formula for `rankNXYSignGen`. -/
theorem rankNXYSignGen_eq_pow {n : ℕ} (isOcc : Fin (2 * n) → Bool)
    (yBits : Fin (2 * n) → Bool) :
    rankNXYSignGen isOcc yBits = (-1 : ℂ) ^ ((boolWeight yBits - 1) / 2 +
      boolWeight (fun t : Fin (2 * n) ↦ yBits t && !isOcc t)) := by rfl

/-- Formula for `rankNIZSignGen`. -/
theorem rankNIZSignGen_eq_pow {n : ℕ} (isOcc : Fin (2 * n) → Bool)
    (zBits : Fin (2 * n) → Bool) :
    rankNIZSignGen isOcc zBits = (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ zBits t && isOcc t) :=
  by rfl

/-- `rankNXYSignGen` has unit modulus (`s * star s = 1`). -/
theorem rankNXYSignGen_mul_star {n : ℕ} (isOcc : Fin (2 * n) → Bool)
    (yBits : Fin (2 * n) → Bool) :
    rankNXYSignGen isOcc yBits * star (rankNXYSignGen isOcc yBits) = 1 := by
  rw [rankNXYSignGen_eq_pow, star_pow, star_neg, star_one, ← mul_pow]; simp

/-- `rankNIZSignGen` has unit modulus (`s * star s = 1`). -/
theorem rankNIZSignGen_mul_star {n : ℕ} (isOcc : Fin (2 * n) → Bool)
    (zBits : Fin (2 * n) → Bool) :
    rankNIZSignGen isOcc zBits * star (rankNIZSignGen isOcc zBits) = 1 := by
  rw [rankNIZSignGen_eq_pow, star_pow, star_neg, star_one, ← mul_pow]; simp

/-- `rankNIZSignGen` on the all-false mask equals `1`. -/
theorem rankNIZSignGen_zero {n : ℕ} (isOcc : Fin (2 * n) → Bool) :
    rankNIZSignGen isOcc (fun _ ↦ false) = 1 := by
  simp [rankNIZSignGen_eq_pow, boolWeight_eq]

/-! ### 2. Fermionic reordering sign for arbitrary `(occ, vir)` -/

/-- Inversion count of a list of `(site, isOcc)` pairs against descending site order. -/
def opListInvCount {N : ℕ} : List (Fin N × Bool) → ℕ
  | [] => 0
  | a :: as => (as.filter fun b ↦ decide (a.1 < b.1)).length + opListInvCount as

/-- Signed operator-list corresponding to `excitationOp occ vir`. -/
def occVirOpList {N n : ℕ} (occ vir : Fin n → Fin N) : List (Fin N × Bool) :=
  (List.ofFn fun q : Fin n ↦ (vir q, false)) ++
    (List.ofFn fun p : Fin n ↦ (occ p, true)).reverse

/-- Parity of the permutation sorting `occVirOpList occ vir` into descending site order. -/
def occVirSortBool {N n : ℕ} (occ vir : Fin n → Fin N) : Bool :=
  decide (Odd (opListInvCount (occVirOpList occ vir)))

/-- Parity of the occupied active-index sum `∑_{isOcc t} t`. -/
def occVirZSignBool {n : ℕ} (isOcc : Fin (2 * n) → Bool) : Bool :=
  decide (Odd (∑ t : Fin (2 * n), if isOcc t then t.val else 0))

/-- Combined fermionic reordering + Jordan–Wigner `Z`-parity phase bit for `(occ, vir)`. -/
def occVirPhaseBool {N n : ℕ} (occ vir : Fin n → Fin N) (active : Fin (2 * n) → Fin N) : Bool :=
  occVirSortBool occ vir ^^ occVirZSignBool (isOccMask occ active)

/-- Phase sign `±1` for `(occ, vir)` relative to `active`. -/
def occVirPhaseSign {N n : ℕ} (occ vir : Fin n → Fin N) (active : Fin (2 * n) → Fin N) : ℂ :=
  if occVirPhaseBool occ vir active then -1 else 1

/-- Evaluation of `occVirPhaseSign`. -/
theorem occVirPhaseSign_eq {N n : ℕ} (occ vir : Fin n → Fin N) (active : Fin (2 * n) → Fin N) :
    occVirPhaseSign occ vir active = if occVirPhaseBool occ vir active then -1 else 1 := by rfl

private noncomputable def jwPairOp {N : ℕ} (p : Fin N × Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  if p.2 then jwAnnihilate N p.1 else jwCreate N p.1

private theorem jwPairOp_anticomm {N : ℕ} {p q : Fin N × Bool} (hne : p.1 ≠ q.1) :
    jwPairOp p * jwPairOp q = -(jwPairOp q * jwPairOp p) := by
  rcases p with ⟨x, bx⟩
  rcases q with ⟨y, by_⟩
  simp only at hne
  cases bx <;> cases by_ <;> simp only [jwPairOp, Bool.false_eq_true, ↓reduceIte]
  · have h := (jwCAR N).anticomm_create x y
    simpa [jwCAR_create] using eq_neg_of_add_eq_zero_left h
  · have h := (jwCAR N).create_mul_annihilate_of_ne hne.symm
    simpa [jwCAR_create, jwCAR_annihilate] using h
  · have h := (jwCAR N).annihilate_mul_create_of_ne hne
    simpa [jwCAR_create, jwCAR_annihilate] using h
  · have h := (jwCAR N).anticomm_annihilate x y
    simpa [jwCAR_annihilate] using eq_neg_of_add_eq_zero_left h

private def insertDescPair {N : ℕ} (x : Fin N × Bool) :
    List (Fin N × Bool) → List (Fin N × Bool)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then y :: insertDescPair x ys else x :: y :: ys

private def sortDescPair {N : ℕ} : List (Fin N × Bool) → List (Fin N × Bool)
  | [] => []
  | x :: xs => insertDescPair x (sortDescPair xs)

private theorem insertDescPair_perm {N : ℕ} (x : Fin N × Bool) (ys : List (Fin N × Bool)) :
    (insertDescPair x ys).Perm (x :: ys) := by
  induction ys with
  | nil => simp [insertDescPair]
  | cons y ys ih =>
    by_cases hlt : x.1 < y.1
    · simp only [insertDescPair, hlt, ↓reduceIte]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
    · simp only [insertDescPair, hlt, ↓reduceIte]; exact List.Perm.refl _

private theorem sortDescPair_perm {N : ℕ} (xs : List (Fin N × Bool)) :
    (sortDescPair xs).Perm xs := by
  induction xs with
  | nil => simp [sortDescPair]
  | cons x xs ih =>
    simp only [sortDescPair]
    exact (insertDescPair_perm x (sortDescPair xs)).trans (List.Perm.cons x ih)

private theorem insertDescPair_pairwise {N : ℕ} {x : Fin N × Bool} {ys : List (Fin N × Bool)}
    (hnd : x.1 ∉ ys.map Prod.fst) (hpw : List.Pairwise (fun a b ↦ b.1 < a.1) ys) :
    List.Pairwise (fun a b ↦ b.1 < a.1) (insertDescPair x ys) := by
  induction ys with
  | nil => simp [insertDescPair]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.mem_cons, not_or] at hnd
    by_cases hlt : x.1 < y.1
    · simp only [insertDescPair, hlt, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hnd.2 hpw.2⟩
      have hmem : z ∈ x :: ys := (insertDescPair_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzy
      · exact hlt
      · exact hpw.1 z hzy
    · simp only [insertDescPair, hlt, ↓reduceIte, List.pairwise_cons]
      have hyx : y.1 < x.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hnd.1)
      refine ⟨fun z hz => ?_, hpw.1, hpw.2⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hyx
      · exact lt_trans (hpw.1 z hzy) hyx

private theorem sortDescPair_pairwise {N : ℕ} (xs : List (Fin N × Bool))
    (hnd : (xs.map Prod.fst).Nodup) :
    List.Pairwise (fun a b ↦ b.1 < a.1) (sortDescPair xs) := by
  induction xs with
  | nil => simp [sortDescPair]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot : x.1 ∉ (sortDescPair xs).map Prod.fst := by
      intro hm
      exact hnd.1 ((sortDescPair_perm xs).map Prod.fst |>.mem_iff.mp hm)
    exact insertDescPair_pairwise hnot (ih hnd.2)

private theorem jwPairOp_insertDescPair {N : ℕ} {x : Fin N × Bool} {ys : List (Fin N × Bool)}
    (hnd : x.1 ∉ ys.map Prod.fst) (hpw : List.Pairwise (fun a b ↦ b.1 < a.1) ys) :
    jwPairOp x * (ys.map jwPairOp).prod =
      ((-1 : ℂ) ^ (ys.filter fun y ↦ decide (x.1 < y.1)).length) •
        ((insertDescPair x ys).map jwPairOp).prod := by
  induction ys with
  | nil => simp [insertDescPair]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.mem_cons, not_or] at hnd
    by_cases hlt : x.1 < y.1
    · simp only [insertDescPair, hlt, ↓reduceIte, List.map_cons, List.prod_cons,
        List.filter_cons, decide_eq_true_eq, List.length_cons]
      have hcomm := jwPairOp_anticomm hnd.1
      rw [← mul_assoc, hcomm, neg_mul, mul_assoc, ih hnd.2 hpw.2, mul_smul_comm, ← neg_smul,
        pow_succ, mul_neg_one]
    · simp only [insertDescPair, hlt, ↓reduceIte, List.map_cons, List.prod_cons]
      have hnil : ((y :: ys).filter fun z ↦ decide (x.1 < z.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact not_lt.mp hlt
        · exact le_trans (le_of_lt (hpw.1 z hzy)) (not_lt.mp hlt)
      rw [hnil, List.length_nil, pow_zero, one_smul]

private theorem jwPairOp_sortDescPair {N : ℕ} (xs : List (Fin N × Bool))
    (hnd : (xs.map Prod.fst).Nodup) :
    (xs.map jwPairOp).prod =
      ((-1 : ℂ) ^ opListInvCount xs) • ((sortDescPair xs).map jwPairOp).prod := by
  induction xs with
  | nil => simp [sortDescPair, opListInvCount]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot : x.1 ∉ (sortDescPair xs).map Prod.fst := by
      intro hm
      exact hnd.1 ((sortDescPair_perm xs).map Prod.fst |>.mem_iff.mp hm)
    have hlen : ((sortDescPair xs).filter fun y ↦ decide (x.1 < y.1)).length =
        (xs.filter fun y ↦ decide (x.1 < y.1)).length :=
      ((sortDescPair_perm xs).filter _).length_eq
    rw [List.map_cons, List.prod_cons, ih hnd.2, mul_smul_comm,
      jwPairOp_insertDescPair hnot (sortDescPair_pairwise xs hnd.2), hlen, smul_smul,
      opListInvCount, pow_add, sortDescPair]
    congr 1; ring

private theorem pairwise_desc_eq_of_perm {N : ℕ} :
    ∀ {l₁ l₂ : List (Fin N × Bool)},
      List.Pairwise (fun a b ↦ b.1 < a.1) l₁ →
      List.Pairwise (fun a b ↦ b.1 < a.1) l₂ →
      l₁.Perm l₂ → l₁ = l₂
  | [], l₂, _, _, hperm => hperm.nil_eq
  | _ :: _, [], _, _, hperm => absurd hperm.symm.nil_eq (by simp)
  | a :: l₁, b :: l₂, hp1, hp2, hperm => by
    rw [List.pairwise_cons] at hp1 hp2
    have ha_mem : a ∈ b :: l₂ := hperm.subset List.mem_cons_self
    have hb_mem : b ∈ a :: l₁ := hperm.symm.subset List.mem_cons_self
    have hab : a = b := by
      rcases List.mem_cons.mp ha_mem with h1 | h1
      · exact h1
      · rcases List.mem_cons.mp hb_mem with h2 | h2
        · exact h2.symm
        · exact absurd (lt_trans (hp2.1 a h1) (hp1.1 b h2)) (lt_irrefl _)
    subst hab
    congr 1
    exact pairwise_desc_eq_of_perm hp1.2 hp2.2 ((List.perm_cons a).mp hperm)

private theorem excitationOp_eq_sorted {N n : ℕ} {occ vir : Fin n → Fin N}
    (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) :
    let active := activeOfOccVir hocc hvir hdisj
    let isOcc := isOccMask occ active
    let descList : List (Fin (2 * n)) :=
      List.ofFn fun i : Fin (2 * n) ↦ ⟨2 * n - 1 - i.val, by omega⟩
    (jwCAR N).excitationOp occ vir =
      (if occVirSortBool occ vir then (-1 : ℂ) else 1) •
        (descList.map fun t ↦ jwPairOp (active t, isOcc t)).prod := by
  intro active isOcc descList
  have hact := activeOfOccVir_strictMono hocc hvir hdisj
  have hL_orig : (jwCAR N).excitationOp occ vir = ((occVirOpList occ vir).map jwPairOp).prod := by
    rw [(jwCAR N).excitationOp_eq, (jwCAR N).createProd_eq_list_prod,
      (jwCAR N).annihilateProd_eq_list_prod]
    simp only [occVirOpList, List.map_append, List.prod_append, List.map_reverse, List.map_ofFn]
    have hcr : (jwCAR N).create ∘ vir = jwPairOp ∘ fun q : Fin n ↦ (vir q, false) := by
      funext q; simp [jwPairOp, jwCAR_create]
    have han : (jwCAR N).annihilate ∘ occ = jwPairOp ∘ fun p : Fin n ↦ (occ p, true) := by
      funext p; simp [jwPairOp, jwCAR_annihilate]
    rw [hcr, han]
  have hnodup : ((occVirOpList occ vir).map Prod.fst).Nodup := by
    have hmap : (occVirOpList occ vir).map Prod.fst =
        List.ofFn vir ++ (List.ofFn occ).reverse := by
      simp [occVirOpList, List.map_append, List.map_reverse, List.map_ofFn, Function.comp_def]
    rw [hmap, List.nodup_append]
    refine ⟨List.nodup_ofFn.mpr hvir, List.nodup_reverse.mpr (List.nodup_ofFn.mpr hocc), ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_ofFn] at hx
    rw [List.mem_reverse, List.mem_ofFn] at hy
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨p, hp⟩ := hy
    exact hdisj p q hp
  let L_sorted : List (Fin N × Bool) := descList.map fun t ↦ (active t, isOcc t)
  have hperm : (occVirOpList occ vir).Perm L_sorted := by
    rw [List.perm_iff_count]
    intro ⟨m, bm⟩
    have h_orig : ((occVirOpList occ vir).count (m, bm)) =
        (if bm then if ∃ p, occ p = m then 1 else 0
         else if ∃ q, vir q = m then 1 else 0) := by
      simp only [occVirOpList, List.count_append, List.count_reverse]
      have h1 : (List.ofFn fun q : Fin n ↦ (vir q, false)).count (m, bm) =
          if bm = false ∧ ∃ q, vir q = m then 1 else 0 := by
        cases bm
        · by_cases hex : ∃ q : Fin n, vir q = m
          · obtain ⟨q₀, hq₀⟩ := hex
            rw [ite_eq_left ⟨rfl, q₀, hq₀⟩, List.count_eq_one_of_mem]
            · exact List.nodup_ofFn.mpr fun a b hab => hvir (by simpa using congrArg Prod.fst hab)
            · rw [List.mem_ofFn]; exact ⟨q₀, by simp [hq₀]⟩
          · rw [ite_eq_right (by rintro ⟨_, h⟩; exact hex h), List.count_eq_zero_of_not_mem]
            rw [List.mem_ofFn]; rintro ⟨q, h⟩; exact hex ⟨q, congrArg Prod.fst h⟩
        · rw [ite_eq_right (by rintro ⟨h, _⟩; cases h), List.count_eq_zero_of_not_mem]
          rw [List.mem_ofFn]; rintro ⟨q, h⟩; exact Bool.false_ne_true (congrArg Prod.snd h)
      have h2 : (List.ofFn fun p : Fin n ↦ (occ p, true)).count (m, bm) =
          if bm = true ∧ ∃ p, occ p = m then 1 else 0 := by
        cases bm
        · rw [ite_eq_right (by rintro ⟨h, _⟩; cases h), List.count_eq_zero_of_not_mem]
          rw [List.mem_ofFn]; rintro ⟨p, h⟩; exact Bool.false_ne_true (congrArg Prod.snd h).symm
        · by_cases hex : ∃ p : Fin n, occ p = m
          · obtain ⟨p₀, hp₀⟩ := hex
            rw [ite_eq_left ⟨rfl, p₀, hp₀⟩, List.count_eq_one_of_mem]
            · exact List.nodup_ofFn.mpr fun a b hab => hocc (by simpa using congrArg Prod.fst hab)
            · rw [List.mem_ofFn]; exact ⟨p₀, by simp [hp₀]⟩
          · rw [ite_eq_right (by rintro ⟨_, h⟩; exact hex h), List.count_eq_zero_of_not_mem]
            rw [List.mem_ofFn]; rintro ⟨p, h⟩; exact hex ⟨p, congrArg Prod.fst h⟩
      rw [h1, h2]
      cases bm <;> simp
    have h_sort : L_sorted.count (m, bm) =
        if (∃ t : Fin (2 * n), active t = m) ∧
            (if ∃ p, occ p = m then true else false) = bm then 1 else 0 := by
      have hnd_s : L_sorted.Nodup := by
        rw [List.nodup_map_iff_inj_on]
        · intro a _ b _ hab
          exact hact.injective (congrArg Prod.fst hab)
        · exact List.nodup_ofFn.mpr fun i j hij => Fin.ext (by
            have := congrArg Fin.val hij; simp only at this; omega)
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · obtain ⟨t₀, ht₀⟩ := hex
        have hmem_t : t₀ ∈ descList := by
          rw [List.mem_ofFn]
          exact ⟨⟨2 * n - 1 - t₀.val, by omega⟩, Fin.ext (by simp; omega)⟩
        by_cases hbm : isOcc t₀ = bm
        · have hmem_s : (m, bm) ∈ L_sorted := by
            rw [List.mem_map]; exact ⟨t₀, hmem_t, by simp [ht₀, hbm]⟩
          rw [List.count_eq_one_of_mem hnd_s hmem_s]
          have hocc_bm : (if ∃ p, occ p = m then true else false) = bm := by
            rw [← hbm]; dsimp only [isOcc]; rw [isOccMask_apply, ← ht₀]
            by_cases ho : ∃ p, occ p = active t₀ <;> simp [ho]
          rw [ite_eq_left ⟨⟨t₀, ht₀⟩, hocc_bm⟩]
        · have hnot_s : (m, bm) ∉ L_sorted := by
            rw [List.mem_map]; rintro ⟨t, _, ht⟩
            have hteq : t = t₀ := hact.injective ((congrArg Prod.fst ht).trans ht₀.symm)
            subst hteq
            exact hbm (congrArg Prod.snd ht)
          rw [List.count_eq_zero_of_not_mem hnot_s]
          have hocc_bm : (if ∃ p, occ p = m then true else false) ≠ bm := by
            intro heq; apply hbm; dsimp only [isOcc]; rw [isOccMask_apply, ht₀]
            by_cases ho : ∃ p, occ p = m <;> simpa [ho] using heq
          rw [ite_eq_right (by rintro ⟨_, h⟩; exact hocc_bm h)]
      · have hnot_s : (m, bm) ∉ L_sorted := by
          rw [List.mem_map]; rintro ⟨t, _, ht⟩; exact hex ⟨t, congrArg Prod.fst ht⟩
        rw [List.count_eq_zero_of_not_mem hnot_s, ite_eq_right (by rintro ⟨h, _⟩; exact hex h)]
    rw [h_orig, h_sort]
    by_cases ho : ∃ p, occ p = m
    · obtain ⟨p, rfl⟩ := ho
      have hex : ∃ t, active t = occ p :=
        (mem_range_activeOfOccVir_iff hocc hvir hdisj (occ p)).mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      have hnv : ¬∃ q, vir q = occ p := by rintro ⟨q, hq⟩; exact hdisj p q hq.symm
      cases bm <;> simp [hex, hnv]
    · by_cases hv : ∃ q, vir q = m
      · obtain ⟨q, rfl⟩ := hv
        have hex : ∃ t, active t = vir q :=
          (mem_range_activeOfOccVir_iff hocc hvir hdisj (vir q)).mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
        cases bm <;> simp [hex, ho]
      · have hne : ¬∃ t, active t = m := by
          rw [mem_range_activeOfOccVir_iff hocc hvir hdisj]
          intro hm; rcases Finset.mem_union.mp hm with hm | hm <;>
            rw [Finset.mem_image] at hm
          · obtain ⟨p, _, hp⟩ := hm; exact ho ⟨p, hp⟩
          · obtain ⟨q, _, hq⟩ := hm; exact hv ⟨q, hq⟩
        cases bm <;> simp [ho, hv, hne]
  have hpw_sorted : List.Pairwise (fun a b ↦ b.1 < a.1) L_sorted := by
    refine List.pairwise_map.mpr ?_
    refine List.pairwise_ofFn.mpr fun i j hij => ?_
    exact hact (Fin.lt_def.mpr (by simp only; omega))
  have hsort_eq : sortDescPair (occVirOpList occ vir) = L_sorted :=
    pairwise_desc_eq_of_perm (sortDescPair_pairwise _ hnodup) hpw_sorted
      ((sortDescPair_perm _).trans hperm)
  rw [hL_orig, jwPairOp_sortDescPair _ hnodup, hsort_eq]
  have hmap_prod : (L_sorted.map jwPairOp).prod =
      (descList.map fun t ↦ jwPairOp (active t, isOcc t)).prod := by
    simp [L_sorted, List.map_map, Function.comp_def]
  rw [hmap_prod]
  congr 1
  simp only [occVirSortBool, decide_eq_true_eq]
  rcases Nat.even_or_odd (opListInvCount (occVirOpList occ vir)) with hev | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev), hev.neg_one_pow]
  · rw [ite_eq_left hodd, hodd.neg_one_pow]

/-! ### 3. General Jordan–Wigner Pauli expansions for arbitrary `(occ, vir)` -/

private theorem pauliZ_pow_gen (k : ℕ) :
    Cslib.Quantum.pauliZ ^ k = if Odd k then Cslib.Quantum.pauliZ else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih]
    by_cases hk : Odd k <;> simp [Nat.odd_add_one, hk, Cslib.Quantum.pauliZ_mul_self]

private theorem pauliLower_mul_pauliZ_pow_gen (k : ℕ) :
    pauliLower * Cslib.Quantum.pauliZ ^ k = ((-1 : ℂ) ^ k) • pauliLower := by
  rw [pauliZ_pow_gen]
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hk), hk.neg_one_pow]; simp
  · rw [ite_eq_left hk, hk.neg_one_pow, pauliLower_mul_Z]; simp

private theorem pauliRaise_mul_pauliZ_pow_gen (k : ℕ) :
    pauliRaise * Cslib.Quantum.pauliZ ^ k = pauliRaise := by
  rw [pauliZ_pow_gen]
  by_cases hk : Odd k
  · simp [hk, pauliRaise_mul_Z]
  · simp [hk]

private theorem jwExcitation_eq_tensorMat_of_disjoint {N n : ℕ}
    {occ vir : Fin n → Fin N} (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) :
    let active := activeOfOccVir hocc hvir hdisj
    let isOcc := isOccMask occ active
    (jwCAR N).excitationOp occ vir =
      (occVirPhaseSign occ vir active * ((2 : ℂ) ^ (2 * n))⁻¹) •
        piKronecker (fun m ↦
          if h : ∃ t : Fin (2 * n), active t = m then
            if isOcc h.choose then Cslib.Quantum.pauliX + Complex.I • pauliY
            else Cslib.Quantum.pauliX - Complex.I • pauliY
          else if jwZStringMask active m then Cslib.Quantum.pauliZ else 1) := by
  classical
  intro active isOcc
  have hact := activeOfOccVir_strictMono hocc hvir hdisj
  let siteFactor (t : Fin (2 * n)) (m : Fin N) : Matrix Bool Bool ℂ :=
    if m = active t then (if isOcc t then pauliLower else pauliRaise)
    else if active t < m then Cslib.Quantum.pauliZ else 1
  let descList : List (Fin (2 * n)) :=
    List.ofFn fun i : Fin (2 * n) ↦ ⟨2 * n - 1 - i.val, by omega⟩
  have hsorted_eq : (descList.map fun t ↦ jwPairOp (active t, isOcc t)).prod =
      ((descList.map siteFactor).map piKronecker).prod := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    by_cases ho : isOcc t
    · simp only [jwPairOp, ho, ↓reduceIte, jwAnnihilate_eq_piKronecker]
      congr 1; funext m; simp [siteFactor, ho]
    · simp only [jwPairOp, ho, Bool.false_eq_true, ↓reduceIte, jwCreate_eq_piKronecker]
      congr 1; funext m; simp [siteFactor, ho]
  rw [excitationOp_eq_sorted hocc hvir hdisj, hsorted_eq, list_prod_piKronecker]
  have hsite_eval : ∀ (m : Fin N),
      ((descList.map siteFactor).map fun M ↦ M m).prod =
        if h : ∃ t : Fin (2 * n), active t = m then
          if isOcc h.choose then ((-1 : ℂ) ^ h.choose.val * (2 : ℂ)⁻¹) •
              (Cslib.Quantum.pauliX + Complex.I • pauliY)
          else (2 : ℂ)⁻¹ • (Cslib.Quantum.pauliX - Complex.I • pauliY)
        else if jwZStringMask active m then Cslib.Quantum.pauliZ else 1 := by
    intro m
    rw [List.map_map]
    have htail : ∀ (k : ℕ) (hk : k ≤ 2 * n),
        (∀ t : Fin (2 * n), t.val < k → active t ≠ m) →
        ((List.ofFn fun i : Fin k ↦ siteFactor ⟨k - 1 - i.val, by omega⟩ m).prod) =
          Cslib.Quantum.pauliZ ^ (Finset.univ.filter fun t : Fin (2 * n) ↦
            t.val < k ∧ active t < m).card := by
      intro k hk hne
      induction k with
      | zero => simp
      | succ k ih =>
        have hlist : List.ofFn (fun i : Fin (k + 1) ↦ siteFactor ⟨k + 1 - 1 - i.val, by omega⟩ m) =
            siteFactor ⟨k, by omega⟩ m ::
              List.ofFn (fun i : Fin k ↦ siteFactor ⟨k - 1 - i.val, by omega⟩ m) := by
          rw [List.ofFn_succ]
          congr 1; congr 1; funext i
          exact congrArg (fun idx => siteFactor idx m) (Fin.ext (by simp; omega))
        rw [hlist, List.prod_cons, ih (by omega) (fun t ht => hne t (by omega))]
        have hnek : active ⟨k, by omega⟩ ≠ m := hne ⟨k, by omega⟩ (by simp)
        have hcard : (Finset.univ.filter fun t : Fin (2 * n) ↦
            t.val < k + 1 ∧ active t < m).card =
            (if active ⟨k, by omega⟩ < m then 1 else 0) +
              (Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < k ∧ active t < m).card := by
          let S₁ := Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < k ∧ active t < m
          let S₂ := Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < k + 1 ∧ active t < m
          by_cases hlt : active ⟨k, by omega⟩ < m
          · rw [ite_eq_left hlt]
            have heq : S₂ = insert ⟨k, by omega⟩ S₁ := by
              ext t; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              constructor
              · intro ⟨ht, hm⟩
                by_cases htk : t.val = k
                · left; exact Fin.ext htk
                · right; exact ⟨by omega, hm⟩
              · rintro (rfl | ⟨ht, hm⟩)
                · exact ⟨by simp, hlt⟩
                · exact ⟨by omega, hm⟩
            have hnotmem : (⟨k, by omega⟩ : Fin (2 * n)) ∉ S₁ := by simp [S₁]
            change S₂.card = 1 + S₁.card
            rw [heq, Finset.card_insert_of_notMem hnotmem]; omega
          · rw [ite_eq_right hlt, zero_add]
            congr 1; ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨ht, hm⟩
              refine ⟨?_, hm⟩
              by_contra hge
              have htk : t = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
              rw [htk] at hm; exact hlt hm
            · intro ⟨ht, hm⟩; exact ⟨by omega, hm⟩
        rw [hcard]
        by_cases hlt : active ⟨k, by omega⟩ < m
        · simp [siteFactor, hnek.symm, hlt, pow_add]
        · simp [siteFactor, hnek.symm, hlt]
    by_cases hex : ∃ t : Fin (2 * n), active t = m
    · rw [dite_eq_left hex]
      set t₀ := hex.choose
      have ht₀ : active t₀ = m := hex.choose_spec
      let leftL : List (Fin (2 * n)) :=
        List.ofFn fun i : Fin (2 * n - 1 - t₀.val) ↦ ⟨2 * n - 1 - i.val, by omega⟩
      let rightL : List (Fin (2 * n)) :=
        List.ofFn fun i : Fin t₀.val ↦ ⟨t₀.val - 1 - i.val, by omega⟩
      have hdesc_split : descList = leftL ++ t₀ :: rightL := by
        apply List.ext_getElem
        · simp [descList, leftL, rightL]; omega
        · intro i hi1 _
          by_cases h1 : i < 2 * n - 1 - t₀.val
          · rw [List.getElem_append_left (by simp [leftL, h1])]
            simp [descList, leftL]
          · rw [List.getElem_append_right (by simp [leftL]; omega)]
            by_cases h2 : i = 2 * n - 1 - t₀.val
            · subst h2; simp [descList, leftL, Fin.ext_iff]; omega
            · rw [List.getElem_cons]
              simp only [rightL, descList, leftL, List.length_ofFn, List.getElem_ofFn]
              have hpos : ¬(i - (2 * n - 1 - t₀.val) = 0) := by omega
              rw [dite_eq_right hpos]
              exact Fin.ext (by simp; omega)
      rw [hdesc_split, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      have hleft_one : (leftL.map ((fun M ↦ M m) ∘ siteFactor)).prod = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        rw [List.mem_map] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        rw [List.mem_ofFn] at ht
        obtain ⟨i, rfl⟩ := ht
        have hgt : t₀ < ⟨2 * n - 1 - i.val, by omega⟩ := by
          simp only [Fin.lt_def]; omega
        have hactgt : m < active ⟨2 * n - 1 - i.val, by omega⟩ :=
          calc m = active t₀ := ht₀.symm
            _ < active ⟨2 * n - 1 - i.val, by omega⟩ := hact hgt
        simp [Function.comp_apply, siteFactor, ne_of_lt hactgt, not_lt.mpr (le_of_lt hactgt)]
      have hright_pow :
          (rightL.map ((fun M ↦ M m) ∘ siteFactor)).prod = Cslib.Quantum.pauliZ ^ t₀.val := by
        have hrmap : rightL.map ((fun M ↦ M m) ∘ siteFactor) =
            List.ofFn (fun i : Fin t₀.val ↦ siteFactor ⟨t₀.val - 1 - i.val, by omega⟩ m) := by
          simp [rightL, List.map_ofFn, Function.comp_def]
        rw [hrmap, htail t₀.val (le_of_lt t₀.isLt) (fun t ht =>
          ne_of_lt (calc active t < active t₀ := hact (Fin.lt_def.mpr ht)
            _ = m := ht₀))]
        congr 1
        have hfilt : (Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < t₀.val ∧ active t < m) =
            Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < t₀.val := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
          intro ht
          exact calc active t < active t₀ := hact (Fin.lt_def.mpr ht)
            _ = m := ht₀
        rw [hfilt]
        have : (Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < t₀.val) =
            Finset.univ.map ⟨fun i : Fin t₀.val ↦ ⟨i.val, by omega⟩,
              fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro ht; exact ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hleft_one, one_mul, hright_pow]
      simp only [Function.comp_apply, siteFactor, ht₀, ↓reduceIte]
      by_cases ho : isOcc t₀ = true
      · rw [ite_eq_left ho, ite_eq_left ho, pauliLower_mul_pauliZ_pow_gen, pauliLower_eq, smul_smul]
        congr 1; ring
      · rw [ite_eq_right ho, ite_eq_right ho, pauliRaise_mul_pauliZ_pow_gen, pauliRaise_eq]
        congr 1; ring
    · rw [dite_eq_right hex]
      have hrmap : descList.map ((fun M ↦ M m) ∘ siteFactor) =
          List.ofFn (fun i : Fin (2 * n) ↦ siteFactor ⟨2 * n - 1 - i.val, by omega⟩ m) := by
        simp [descList, List.map_ofFn, Function.comp_def]
      rw [hrmap, htail (2 * n) le_rfl (fun t _ ht => hex ⟨t, ht⟩)]
      have hfilt : (Finset.univ.filter fun t : Fin (2 * n) ↦ t.val < 2 * n ∧ active t < m) =
          Finset.univ.filter fun t : Fin (2 * n) ↦ active t < m := by
        ext t; simp
      rw [hfilt, pauliZ_pow_gen, jwZStringMask_eq_decide]
      by_cases hodd : Odd (Finset.univ.filter fun t : Fin (2 * n) ↦ active t < m).card <;>
        simp [hodd]
  ext y x
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, hsite_eval]
  let S : Finset (Fin N) := Finset.univ.image active
  rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, ← mul_assoc, ← mul_assoc]
  congr 1
  · rw [Finset.prod_image (fun a _ b _ hab => hact.injective hab),
      Finset.prod_image (fun a _ b _ hab => hact.injective hab)]
    have hpoint : ∀ t : Fin (2 * n),
        (if h : ∃ t' : Fin (2 * n), active t' = active t then
          if isOcc h.choose then ((-1 : ℂ) ^ h.choose.val * (2 : ℂ)⁻¹) •
              (Cslib.Quantum.pauliX + Complex.I • pauliY)
          else (2 : ℂ)⁻¹ • (Cslib.Quantum.pauliX - Complex.I • pauliY)
        else if jwZStringMask active (active t) then Cslib.Quantum.pauliZ else 1)
          (y (active t)) (x (active t)) =
        ((if isOcc t then (-1 : ℂ) ^ t.val else 1) * (2 : ℂ)⁻¹) *
        ((if h : ∃ t' : Fin (2 * n), active t' = active t then
          if isOcc h.choose then Cslib.Quantum.pauliX + Complex.I • pauliY
          else Cslib.Quantum.pauliX - Complex.I • pauliY
        else if jwZStringMask active (active t) then Cslib.Quantum.pauliZ else 1)
          (y (active t)) (x (active t))) := by
      intro t
      have hex : ∃ t' : Fin (2 * n), active t' = active t := ⟨t, rfl⟩
      rw [dite_eq_left hex, dite_eq_left hex, hact.injective hex.choose_spec]
      by_cases ho : isOcc t = true <;> simp [ho]
    rw [Finset.prod_congr rfl fun t _ => hpoint t, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    have hsign_prod : (∏ t : Fin (2 * n), if isOcc t then (-1 : ℂ) ^ t.val else 1) =
        (-1 : ℂ) ^ ∑ t : Fin (2 * n), (if isOcc t then t.val else 0) := by
      have hrew : (fun t : Fin (2 * n) ↦ if isOcc t then (-1 : ℂ) ^ t.val else 1) =
          fun t : Fin (2 * n) ↦ (-1 : ℂ) ^ (if isOcc t then t.val else 0) := by
        funext t; cases isOcc t <;> simp
      rw [hrew, Finset.prod_pow_eq_pow_sum]
    have hphase_eq : (if occVirSortBool occ vir = true then (-1 : ℂ) else 1) *
        (-1 : ℂ) ^ ∑ t : Fin (2 * n), (if isOcc t then t.val else 0) =
        occVirPhaseSign occ vir active := by
      rw [occVirPhaseSign, occVirPhaseBool]
      have hz_pow : (-1 : ℂ) ^ ∑ t : Fin (2 * n), (if isOcc t then t.val else 0) =
          if occVirZSignBool isOcc then -1 else 1 := by
        rw [occVirZSignBool]
        rcases Nat.even_or_odd (∑ t : Fin (2 * n), if isOcc t then t.val else 0) with hev | ho
        · simp [Nat.not_odd_iff_even.mpr hev, hev.neg_one_pow]
        · simp [ho, ho.neg_one_pow]
      rw [hz_pow]
      cases occVirSortBool occ vir <;> cases occVirZSignBool isOcc <;> norm_num
    rw [hsign_prod, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [hphase_eq]
  · refine Finset.prod_congr rfl fun m hm => ?_
    have hnot : ¬∃ t : Fin (2 * n), active t = m := by
      rintro ⟨t, rfl⟩
      exact Finset.mem_compl.mp hm (Finset.mem_image_of_mem active (Finset.mem_univ t))
    rw [dite_eq_right hnot, dite_eq_right hnot]

private theorem complex_I_pow_odd_gen {k : ℕ} (hk : Odd k) :
    Complex.I ^ k = Complex.I * (-1 : ℂ) ^ ((k - 1) / 2) := by
  obtain ⟨m, rfl⟩ := hk
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hdiv, pow_succ, pow_mul, Complex.I_sq, mul_comm]

private theorem complex_I_pow_even_gen {k : ℕ} (hk : Even k) :
    Complex.I ^ k = (-1 : ℂ) ^ (k / 2) := by
  obtain ⟨m, rfl⟩ := hk
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, ← two_mul, pow_mul, Complex.I_sq]

/-- **Exact general rank-`n` Jordan–Wigner expansion of `A - A†` for arbitrary disjoint
occupied/virtual orbital tuples** (`main.tex:159–179, 477`): for any injective, mutually disjoint
`occ vir : Fin n → Fin N` (`n ≥ 1`), with sorted active sites `active = activeOfOccVir ...` and
occupied mask `isOcc = isOccMask occ active`,
`A - A† = (occVirPhaseSign occ vir active * i / 2^(2n-1)) • ∑_{|y| odd} ...`. -/
theorem jwRankN_generator_eq_sum_of_disjoint {N n : ℕ} (hn : 1 ≤ n)
    {occ vir : Fin n → Fin N} (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) :
    let active := activeOfOccVir hocc hvir hdisj
    let isOcc := isOccMask occ active
    (jwCAR N).uccGenerator occ vir =
      (occVirPhaseSign occ vir active * Complex.I * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ yBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b)),
          rankNXYSignGen isOcc yBits • pauliStringMat (rankNXYString active yBits) := by
  classical
  intro active isOcc
  have hact := activeOfOccVir_strictMono hocc hvir hdisj
  have hE := jwExcitation_eq_tensorMat_of_disjoint hocc hvir hdisj
  dsimp only at hE
  have hexpand : piKronecker (fun m ↦
      if h : ∃ t : Fin (2 * n), active t = m then
        if isOcc h.choose then Cslib.Quantum.pauliX + Complex.I • pauliY
        else Cslib.Quantum.pauliX - Complex.I • pauliY
      else if jwZStringMask active m then Cslib.Quantum.pauliZ else 1) =
      ∑ yBits : Fin (2 * n) → Bool,
        (Complex.I ^ boolWeight yBits *
          (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ yBits t && !isOcc t)) •
        pauliStringMat (rankNXYString active yBits) := by
    let A : Fin (2 * n) → Matrix Bool Bool ℂ := fun _ ↦ Cslib.Quantum.pauliX
    let B : Fin (2 * n) → Matrix Bool Bool ℂ := fun t ↦
      (if isOcc t then Complex.I else -Complex.I) • pauliY
    let bg : Fin N → Matrix Bool Bool ℂ := fun m ↦
      if jwZStringMask active m then Cslib.Quantum.pauliZ else 1
    have hfn : (fun m ↦
        if h : ∃ t : Fin (2 * n), active t = m then
          if isOcc h.choose then Cslib.Quantum.pauliX + Complex.I • pauliY
          else Cslib.Quantum.pauliX - Complex.I • pauliY
        else if jwZStringMask active m then Cslib.Quantum.pauliZ else 1) =
        (fun m ↦
          if h : ∃ t : Fin (2 * n), active t = m then A h.choose + B h.choose else bg m) := by
      funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · rw [dite_eq_left hex, dite_eq_left hex]
        cases hco : isOcc hex.choose <;> simp [A, B, hco, sub_eq_add_neg]
      · rw [dite_eq_right hex, dite_eq_right hex]
    rw [hfn, piKronecker_split_active active hact.injective A B bg]
    refine Finset.sum_congr rfl fun yBits _ => ?_
    ext y x
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, pauliStringMat_eq_piKronecker]
    let S : Finset (Fin N) := Finset.univ.image active
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, ← mul_assoc]
    congr 1
    · rw [Finset.prod_image (fun a _ b _ hab => hact.injective hab),
        Finset.prod_image (fun a _ b _ hab => hact.injective hab)]
      have hterm : ∀ t : Fin (2 * n),
          (if h : ∃ t' : Fin (2 * n), active t' = active t then
            if yBits h.choose then B h.choose else A h.choose
          else bg (active t)) (y (active t)) (x (active t)) =
          (if yBits t then (if isOcc t then Complex.I else -Complex.I) else 1) *
          pauliLetterMat (rankNXYString active yBits (active t))
            (y (active t)) (x (active t)) := by
        intro t
        have hex : ∃ t' : Fin (2 * n), active t' = active t := ⟨t, rfl⟩
        rw [dite_eq_left hex, hact.injective hex.choose_spec, rankNXYString_apply_active hact]
        cases yBits t <;> cases ho : isOcc t <;> simp [A, B, ho, -Cslib.Quantum.pauliY_apply]
      rw [Finset.prod_congr rfl fun t _ => hterm t, Finset.prod_mul_distrib]
      congr 1
      have hprodI : (∏ t : Fin (2 * n),
          if yBits t then (if isOcc t then Complex.I else -Complex.I) else 1) =
          (∏ t : Fin (2 * n), if yBits t then Complex.I else 1) *
          (∏ t : Fin (2 * n), if yBits t then (if isOcc t then (1 : ℂ) else -1) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        cases yBits t <;> cases isOcc t <;> simp
      rw [hprodI]
      congr 1
      · rw [← Finset.prod_filter, Finset.prod_const, ← boolWeight_eq]
      · have hrew : (∏ t : Fin (2 * n),
            if yBits t then (if isOcc t then (1 : ℂ) else -1) else 1) =
            ∏ t : Fin (2 * n), if (yBits t && !isOcc t) = true then (-1 : ℂ) else 1 := by
          refine Finset.prod_congr rfl fun t _ => ?_
          cases yBits t <;> cases isOcc t <;> simp
        rw [hrew, ← Finset.prod_filter, Finset.prod_const, ← boolWeight_eq]
    · refine Finset.prod_congr rfl fun m hm => ?_
      have hnot : ¬∃ t : Fin (2 * n), active t = m := by
        rintro ⟨t, rfl⟩
        exact Finset.mem_compl.mp hm (Finset.mem_image_of_mem active (Finset.mem_univ t))
      rw [dite_eq_right hnot, rankNXYString_apply_inactive _ (fun t ht => hnot ⟨t, ht⟩)]
      by_cases hmask : jwZStringMask active m <;> simp [bg, hmask]
  rw [(jwCAR N).uccGenerator_eq, star_eq_conjTranspose, hE, hexpand,
    conjTranspose_smul, conjTranspose_sum]
  have hstar_term : ∀ yBits : Fin (2 * n) → Bool,
      ((Complex.I ^ boolWeight yBits *
        (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ yBits t && !isOcc t)) •
        pauliStringMat (rankNXYString active yBits))ᴴ =
      (star (Complex.I ^ boolWeight yBits) *
        (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ yBits t && !isOcc t)) •
        pauliStringMat (rankNXYString active yBits) := by
    intro yBits
    rw [conjTranspose_smul, (pauliStringMat_isHermitian _).eq, star_mul, star_pow, star_neg,
      star_one, mul_comm]
  rw [Finset.sum_congr rfl fun yBits _ => hstar_term yBits]
  have hstar_c : star (occVirPhaseSign occ vir active * ((2 : ℂ) ^ (2 * n))⁻¹) =
      occVirPhaseSign occ vir active * ((2 : ℂ) ^ (2 * n))⁻¹ := by
    simp only [occVirPhaseSign, star_mul', star_inv₀, star_pow]
    cases occVirPhaseBool occ vir active <;> simp
  rw [hstar_c, ← smul_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b))]
  have heven_zero : ∑ yBits ∈ Finset.univ.filter
      (fun b : Fin (2 * n) → Bool ↦ ¬Odd (boolWeight b)),
      ((Complex.I ^ boolWeight yBits *
          (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ yBits t && !isOcc t)) •
          pauliStringMat (rankNXYString active yBits) -
        (star (Complex.I ^ boolWeight yBits) *
          (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ yBits t && !isOcc t)) •
          pauliStringMat (rankNXYString active yBits)) = 0 := by
    refine Finset.sum_eq_zero fun yBits hy => ?_
    have hev : Even (boolWeight yBits) := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hy).2
    rw [complex_I_pow_even_gen hev, star_pow, star_neg, star_one, sub_self]
  rw [heven_zero, add_zero, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun yBits hy => ?_
  have hodd : Odd (boolWeight yBits) := (Finset.mem_filter.mp hy).2
  rw [complex_I_pow_odd_gen hodd, star_mul, star_pow, star_neg, star_one, Complex.star_def,
    Complex.conj_I, ← sub_smul, smul_smul, smul_smul, rankNXYSignGen]
  congr 1
  have hpow : (2 : ℂ) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h2n, pow_succ']
  rw [hpow, mul_inv, pow_add]
  ring

private theorem jwNumberProd_eq_tensorMat_of_disjoint {N n : ℕ}
    {occ vir : Fin n → Fin N} (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) (flip : Bool) :
    let active := activeOfOccVir hocc hvir hdisj
    let isOcc := isOccMask occ active
    (if flip then (jwCAR N).holeProd (List.ofFn vir) * (jwCAR N).numberProd (List.ofFn occ)
     else (jwCAR N).numberProd (List.ofFn vir) * (jwCAR N).holeProd (List.ofFn occ)) =
      (((2 : ℂ) ^ (2 * n))⁻¹) •
        piKronecker (fun m ↦
          if h : ∃ t : Fin (2 * n), active t = m then
            if isOcc h.choose ^^ flip then
              (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ
            else (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ
          else 1) := by
  classical
  intro active isOcc
  have hact := activeOfOccVir_strictMono hocc hvir hdisj
  have hnum_mat (k : Fin N) : (jwCAR N).numberOp k =
      ((2 : ℂ)⁻¹) • piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
        ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ)) := by
    rw [jwNumber_eq]
    have h12 : (1 / 2 : ℂ) = (2 : ℂ)⁻¹ := by ring
    rw [h12]; congr 1
    ext y x
    simp only [Matrix.sub_apply, pauliZOp_eq, qubitEmbedMat_eq_piKronecker, piKronecker_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, Matrix.sub_apply]
    have h1 : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
        (1 : Matrix Bool Bool ℂ) (y k) (x k) *
          ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) := by
      rw [Finset.mul_prod_erase Finset.univ (fun m => (1 : Matrix Bool Bool ℂ) (y m) (x m))
        (Finset.mem_univ k), ← piKronecker_apply, piKronecker_one]
    have h2 : (∏ m ∈ Finset.univ.erase k,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k Cslib.Quantum.pauliZ m (y m) (x m)) =
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
      Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    have h3 : (∏ m ∈ Finset.univ.erase k,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
          ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ) m (y m) (x m)) =
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
      Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [h2, h3, h1, sub_mul]
  have hhole_mat (k : Fin N) :
      (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) - (jwCAR N).numberOp k =
      ((2 : ℂ)⁻¹) • piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
        ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ)) := by
    rw [jwNumber_eq]
    have hcomb : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) -
        ((1 / 2 : ℂ)) • (1 - pauliZOp k) = ((2 : ℂ)⁻¹) • (1 + pauliZOp k) := by
      ext y x; simp; ring
    rw [hcomb]; congr 1
    ext y x
    simp only [Matrix.add_apply, pauliZOp_eq, qubitEmbedMat_eq_piKronecker, piKronecker_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Function.update_self, Matrix.add_apply]
    have h1 : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
        (1 : Matrix Bool Bool ℂ) (y k) (x k) *
          ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) := by
      rw [Finset.mul_prod_erase Finset.univ (fun m => (1 : Matrix Bool Bool ℂ) (y m) (x m))
        (Finset.mem_univ k), ← piKronecker_apply, piKronecker_one]
    have h2 : (∏ m ∈ Finset.univ.erase k,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k Cslib.Quantum.pauliZ m (y m) (x m)) =
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
      Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    have h3 : (∏ m ∈ Finset.univ.erase k,
        Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
          ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ) m (y m) (x m)) =
        ∏ m ∈ Finset.univ.erase k, (1 : Matrix Bool Bool ℂ) (y m) (x m) :=
      Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [h2, h3, h1, add_mul]
  have hlist_site (l : List (Fin N)) (hl : l.Nodup) (f : Fin N → Matrix Bool Bool ℂ) :
      (l.map fun k ↦ ((2 : ℂ)⁻¹) • piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ))
          k (f k))).prod =
        (((2 : ℂ) ^ l.length)⁻¹) • piKronecker (fun m ↦ if m ∈ l then f m else 1) := by
    induction l with
    | nil => simp [piKronecker_one]
    | cons a as ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih hl.2, smul_mul_assoc,
        mul_smul_comm, smul_smul, piKronecker_mul]
      congr 1
      · rw [pow_succ', mul_inv, mul_comm]
      · congr 1; funext m
        by_cases hma : m = a
        · subst hma; simp [hl.1]
        · simp [hma]
  have hvir_nodup : (List.ofFn vir).Nodup := List.nodup_ofFn.mpr hvir
  have hocc_nodup : (List.ofFn occ).Nodup := List.nodup_ofFn.mpr hocc
  have hmem_occ_iff (t : Fin (2 * n)) :
      active t ∈ List.ofFn occ ↔ isOcc t = true := by
    dsimp only [isOcc]
    rw [List.mem_ofFn, isOccMask_apply, decide_eq_true_eq]
  have hmem_vir_iff (t : Fin (2 * n)) :
      active t ∈ List.ofFn vir ↔ isOcc t = false := by
    dsimp only [isOcc]
    rw [List.mem_ofFn, isOccMask_apply, decide_eq_false_iff_not]
    constructor
    · rintro ⟨q, hq⟩ ⟨p, hp⟩
      exact hdisj p q (hp.trans hq.symm)
    · intro hno
      have hm := activeOfOccVir_mem hocc hvir hdisj t
      rcases Finset.mem_union.mp hm with ho | hv
      · rw [Finset.mem_image] at ho
        obtain ⟨p, _, hp⟩ := ho
        exact absurd ⟨p, hp⟩ hno
      · rw [Finset.mem_image] at hv
        obtain ⟨q, _, hq⟩ := hv
        exact ⟨q, hq⟩
  have hnot_active (m : Fin N) (hnot : ¬∃ t : Fin (2 * n), active t = m) :
      m ∉ List.ofFn vir ∧ m ∉ List.ofFn occ := by
    constructor
    · rw [List.mem_ofFn]; rintro ⟨q, rfl⟩
      apply hnot
      exact (mem_range_activeOfOccVir_iff hocc hvir hdisj (vir q)).mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
    · rw [List.mem_ofFn]; rintro ⟨p, rfl⟩
      apply hnot
      exact (mem_range_activeOfOccVir_iff hocc hvir hdisj (occ p)).mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    rw [(jwCAR N).numberProd_eq_list_prod, (jwCAR N).holeProd_eq_list_prod]
    have h1 : ((List.ofFn vir).map (jwCAR N).numberOp).prod =
        (((2 : ℂ) ^ n)⁻¹) • piKronecker (fun m ↦
          if m ∈ List.ofFn vir then (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ else 1) := by
      have hmap : (List.ofFn vir).map (jwCAR N).numberOp =
          (List.ofFn vir).map (fun k ↦ ((2 : ℂ)⁻¹) •
            piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
              ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ))) :=
        List.map_congr_left fun k _ => hnum_mat k
      rw [hmap, hlist_site _ hvir_nodup, List.length_ofFn]
    have h2 : ((List.ofFn occ).map fun k ↦ 1 - (jwCAR N).numberOp k).prod =
        (((2 : ℂ) ^ n)⁻¹) • piKronecker (fun m ↦
          if m ∈ List.ofFn occ then (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ else 1) := by
      have hmap : (List.ofFn occ).map (fun k ↦ 1 - (jwCAR N).numberOp k) =
          (List.ofFn occ).map (fun k ↦ ((2 : ℂ)⁻¹) •
            piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
              ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ))) :=
        List.map_congr_left fun k _ => hhole_mat k
      rw [hmap, hlist_site _ hocc_nodup, List.length_ofFn]
    rw [h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul, piKronecker_mul]
    congr 1
    · rw [← mul_inv, ← pow_add, two_mul]
    · congr 1; funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · rw [dite_eq_left hex]
        set t₀ := hex.choose
        have ht₀ : active t₀ = m := hex.choose_spec
        rw [← ht₀]
        cases ho : isOcc t₀
        · have hv : active t₀ ∈ List.ofFn vir := (hmem_vir_iff t₀).mpr ho
          have hno : active t₀ ∉ List.ofFn occ := by rw [hmem_occ_iff, ho]; decide
          simp [hv, hno]
        · have hv : active t₀ ∉ List.ofFn vir := by rw [hmem_vir_iff, ho]; decide
          have hno : active t₀ ∈ List.ofFn occ := (hmem_occ_iff t₀).mpr ho
          simp [hv, hno]
      · rw [dite_eq_right hex]
        have ⟨hv, ho⟩ := hnot_active m hex
        simp [hv, ho]
  · simp only [↓reduceIte, Bool.xor_true]
    rw [(jwCAR N).numberProd_eq_list_prod, (jwCAR N).holeProd_eq_list_prod]
    have h1 : ((List.ofFn vir).map fun k ↦ 1 - (jwCAR N).numberOp k).prod =
        (((2 : ℂ) ^ n)⁻¹) • piKronecker (fun m ↦
          if m ∈ List.ofFn vir then (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ else 1) := by
      have hmap : (List.ofFn vir).map (fun k ↦ 1 - (jwCAR N).numberOp k) =
          (List.ofFn vir).map (fun k ↦ ((2 : ℂ)⁻¹) •
            piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
              ((1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ))) :=
        List.map_congr_left fun k _ => hhole_mat k
      rw [hmap, hlist_site _ hvir_nodup, List.length_ofFn]
    have h2 : ((List.ofFn occ).map (jwCAR N).numberOp).prod =
        (((2 : ℂ) ^ n)⁻¹) • piKronecker (fun m ↦
          if m ∈ List.ofFn occ then (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ else 1) := by
      have hmap : (List.ofFn occ).map (jwCAR N).numberOp =
          (List.ofFn occ).map (fun k ↦ ((2 : ℂ)⁻¹) •
            piKronecker (Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) k
              ((1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ))) :=
        List.map_congr_left fun k _ => hnum_mat k
      rw [hmap, hlist_site _ hocc_nodup, List.length_ofFn]
    rw [h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul, piKronecker_mul]
    congr 1
    · rw [← mul_inv, ← pow_add, two_mul]
    · congr 1; funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · rw [dite_eq_left hex]
        set t₀ := hex.choose
        have ht₀ : active t₀ = m := hex.choose_spec
        rw [← ht₀]
        cases ho : isOcc t₀
        · have hv : active t₀ ∈ List.ofFn vir := (hmem_vir_iff t₀).mpr ho
          have hno : active t₀ ∉ List.ofFn occ := by rw [hmem_occ_iff, ho]; decide
          simp [hv, hno]
        · have hv : active t₀ ∉ List.ofFn vir := by rw [hmem_vir_iff, ho]; decide
          have hno : active t₀ ∈ List.ofFn occ := (hmem_occ_iff t₀).mpr ho
          simp [hv, hno]
      · rw [dite_eq_right hex]
        have ⟨hv, ho⟩ := hnot_active m hex
        simp [hv, ho]

private theorem boolWeight_split_mask {n : ℕ} (isOcc b : Fin (2 * n) → Bool) :
    boolWeight b =
      boolWeight (fun t : Fin (2 * n) ↦ b t && isOcc t) +
      boolWeight (fun t : Fin (2 * n) ↦ b t && !isOcc t) := by
  classical
  have hsum : (Finset.univ.filter fun t : Fin (2 * n) ↦ b t = true) =
      (Finset.univ.filter fun t : Fin (2 * n) ↦ (b t && isOcc t) = true) ∪
      (Finset.univ.filter fun t : Fin (2 * n) ↦ (b t && !isOcc t) = true) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Bool.and_eq_true,
      Bool.not_eq_true']
    cases b t <;> cases isOcc t <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter fun t : Fin (2 * n) ↦ (b t && isOcc t) = true)
      (Finset.univ.filter fun t : Fin (2 * n) ↦ (b t && !isOcc t) = true) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      Bool.not_eq_true'] at ht1 ht2
    rw [ht1.2] at ht2; cases ht2.2
  rw [boolWeight_eq, boolWeight_eq, boolWeight_eq, hsum, Finset.card_union_of_disjoint hdisj]

/-- **Exact general rank-`n` Jordan–Wigner expansion of the projector `P` for arbitrary disjoint
occupied/virtual orbital tuples** (`main.tex:159–179, 477`). -/
theorem jwRankN_projector_eq_sum_of_disjoint {N n : ℕ} (hn : 1 ≤ n)
    {occ vir : Fin n → Fin N} (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) :
    let active := activeOfOccVir hocc hvir hdisj
    let isOcc := isOccMask occ active
    (jwCAR N).uccProjector occ vir =
      (((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ zBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Even (boolWeight b)),
          rankNIZSignGen isOcc zBits • pauliStringMat (rankNIZString active zBits) := by
  classical
  intro active isOcc
  have hact := activeOfOccVir_strictMono hocc hvir hdisj
  have h0 := jwNumberProd_eq_tensorMat_of_disjoint hocc hvir hdisj false
  have h1 := jwNumberProd_eq_tensorMat_of_disjoint hocc hvir hdisj true
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at h0
  simp only [↓reduceIte, Bool.xor_true] at h1
  have hexp (flip : Bool) :
      piKronecker (fun m ↦
        if h : ∃ t : Fin (2 * n), active t = m then
          if isOcc h.choose ^^ flip then
            (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ
          else (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ
        else 1) =
      ∑ zBits : Fin (2 * n) → Bool,
        ((-1 : ℂ) ^ (if flip then boolWeight (fun t : Fin (2 * n) ↦ zBits t && isOcc t)
          else boolWeight (fun t : Fin (2 * n) ↦ zBits t && !isOcc t))) •
        pauliStringMat (rankNIZString active zBits) := by
    let A : Fin (2 * n) → Matrix Bool Bool ℂ := fun _ ↦ 1
    let B : Fin (2 * n) → Matrix Bool Bool ℂ := fun t ↦
      (if isOcc t ^^ flip then (1 : ℂ) else -1) • Cslib.Quantum.pauliZ
    have hfn : (fun m ↦
        if h : ∃ t : Fin (2 * n), active t = m then
          if isOcc h.choose ^^ flip then
            (1 : Matrix Bool Bool ℂ) + Cslib.Quantum.pauliZ
          else (1 : Matrix Bool Bool ℂ) - Cslib.Quantum.pauliZ
        else 1) =
        (fun m ↦ if h : ∃ t : Fin (2 * n), active t = m then A h.choose + B h.choose else 1) := by
      funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · rw [dite_eq_left hex, dite_eq_left hex]
        cases flip <;> cases hco : isOcc hex.choose <;> simp [A, B, hco, sub_eq_add_neg]
      · rw [dite_eq_right hex, dite_eq_right hex]
    rw [hfn, piKronecker_split_active active hact.injective A B (fun _ ↦ 1)]
    refine Finset.sum_congr rfl fun zBits _ => ?_
    ext y x
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, pauliStringMat_eq_piKronecker]
    let S : Finset (Fin N) := Finset.univ.image active
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, ← mul_assoc]
    congr 1
    · rw [Finset.prod_image (fun a _ b _ hab => hact.injective hab),
        Finset.prod_image (fun a _ b _ hab => hact.injective hab)]
      have hterm : ∀ t : Fin (2 * n),
          (if h : ∃ t' : Fin (2 * n), active t' = active t then
            if zBits h.choose then B h.choose else A h.choose
          else 1) (y (active t)) (x (active t)) =
          (if zBits t then (if isOcc t ^^ flip then (1 : ℂ) else -1) else 1) *
          pauliLetterMat (rankNIZString active zBits (active t))
            (y (active t)) (x (active t)) := by
        intro t
        have hex : ∃ t' : Fin (2 * n), active t' = active t := ⟨t, rfl⟩
        rw [dite_eq_left hex, hact.injective hex.choose_spec, rankNIZString_apply_active hact]
        cases zBits t <;> cases flip <;> cases ho : isOcc t <;> simp [A, B, ho] <;>
          split_ifs <;> simp
      rw [Finset.prod_congr rfl fun t _ => hterm t, Finset.prod_mul_distrib]
      congr 1
      cases flip
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        have hrew : (∏ t : Fin (2 * n), if zBits t then (if isOcc t then (1 : ℂ) else -1) else 1) =
            ∏ t : Fin (2 * n), if (zBits t && !isOcc t) = true then (-1 : ℂ) else 1 := by
          refine Finset.prod_congr rfl fun t _ => ?_
          cases zBits t <;> cases isOcc t <;> simp
        rw [hrew, ← Finset.prod_filter, Finset.prod_const, ← boolWeight_eq]
      · simp only [↓reduceIte, Bool.xor_true]
        have hrew : (∏ t : Fin (2 * n),
            if zBits t then (if (!isOcc t) = true then (1 : ℂ) else -1) else 1) =
            ∏ t : Fin (2 * n), if (zBits t && isOcc t) = true then (-1 : ℂ) else 1 := by
          refine Finset.prod_congr rfl fun t _ => ?_
          cases zBits t <;> cases isOcc t <;> simp
        rw [hrew, ← Finset.prod_filter, Finset.prod_const, ← boolWeight_eq]
    · refine Finset.prod_congr rfl fun m hm => ?_
      have hnot : ¬∃ t : Fin (2 * n), active t = m := by
        rintro ⟨t, rfl⟩
        exact Finset.mem_compl.mp hm (Finset.mem_image_of_mem active (Finset.mem_univ t))
      rw [dite_eq_right hnot, rankNIZString_apply_inactive _ (fun t ht => hnot ⟨t, ht⟩),
        pauliLetterMat_I]
  rw [(jwCAR N).uccProjector_eq, h0, h1]
  have he0 := hexp false
  have he1 := hexp true
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at he0
  simp only [↓reduceIte, Bool.xor_true] at he1
  rw [he0, he1, ← smul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Fin (2 * n) → Bool ↦ Even (boolWeight b))]
  have hodd_zero : ∑ zBits ∈ Finset.univ.filter
      (fun b : Fin (2 * n) → Bool ↦ ¬Even (boolWeight b)),
      (((-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ zBits t && !isOcc t)) •
          pauliStringMat (rankNIZString active zBits) +
        ((-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ zBits t && isOcc t)) •
          pauliStringMat (rankNIZString active zBits)) = 0 := by
    refine Finset.sum_eq_zero fun zBits hz => ?_
    rw [← add_smul]
    have hodd : Odd (boolWeight zBits) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hz).2
    rw [boolWeight_split_mask isOcc zBits] at hodd
    set a := boolWeight (fun t : Fin (2 * n) ↦ zBits t && isOcc t)
    set b := boolWeight (fun t : Fin (2 * n) ↦ zBits t && !isOcc t)
    have hsum0 : (-1 : ℂ) ^ b + (-1 : ℂ) ^ a = 0 := by
      rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
      · exact absurd (ha.add hb) (Nat.not_even_iff_odd.mpr hodd)
      · rw [ha.neg_one_pow, hb.neg_one_pow]; ring
      · rw [ha.neg_one_pow, hb.neg_one_pow]; ring
      · exact absurd (ha.add_odd hb) (Nat.not_even_iff_odd.mpr hodd)
    rw [hsum0, zero_smul]
  rw [hodd_zero, add_zero, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun zBits hz => ?_
  have hev : Even (boolWeight zBits) := (Finset.mem_filter.mp hz).2
  rw [boolWeight_split_mask isOcc zBits] at hev
  set a := boolWeight (fun t : Fin (2 * n) ↦ zBits t && isOcc t)
  set b := boolWeight (fun t : Fin (2 * n) ↦ zBits t && !isOcc t)
  have hsame : (-1 : ℂ) ^ b = (-1 : ℂ) ^ a := by
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
    · rw [ha.neg_one_pow, hb.neg_one_pow]
    · exact absurd hev (Nat.not_even_iff_odd.mpr (ha.add_odd hb))
    · exact absurd hev (Nat.not_even_iff_odd.mpr (ha.add_even hb))
    · rw [ha.neg_one_pow, hb.neg_one_pow]
  rw [← add_smul, hsame, smul_smul, smul_smul, rankNIZSignGen]
  congr 1
  have hpow : (2 : ℂ) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h2n, pow_succ']
  rw [hpow, mul_inv]
  ring

/-- **Exact general rank-`n` Jordan–Wigner expansion of `exp(θ (A - A†))` for arbitrary
disjoint occupied/virtual orbital tuples** (`main.tex:153–179, 477`). -/
theorem jwRankN_uccFactor_eq_sum_of_disjoint {N n : ℕ} (hn : 1 ≤ n)
    {occ vir : Fin n → Fin N} (hocc : Function.Injective occ) (hvir : Function.Injective vir)
    (hdisj : ∀ p q : Fin n, occ p ≠ vir q) (θ : ℝ) :
    let active := activeOfOccVir hocc hvir hdisj
    let isOcc := isOccMask occ active
    NormedSpace.exp ((θ : ℂ) • (jwCAR N).uccGenerator occ vir) =
      1 +
      ((Complex.I * Real.sin θ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ yBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b)),
          (occVirPhaseSign occ vir active * rankNXYSignGen isOcc yBits) •
            pauliStringMat (rankNXYString active yBits) +
      (((Real.cos θ - 1 : ℝ) : ℂ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ zBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Even (boolWeight b)),
          rankNIZSignGen isOcc zBits • pauliStringMat (rankNIZString active zBits) := by
  intro active isOcc
  rw [(jwCAR N).uccFactor_exp_eq hn hocc hvir hdisj θ,
    jwRankN_generator_eq_sum_of_disjoint hn hocc hvir hdisj,
    jwRankN_projector_eq_sum_of_disjoint hn hocc hvir hdisj,
    smul_smul, smul_smul]
  have hxy_pull :
      ((Real.sin θ : ℂ) *
          (occVirPhaseSign occ vir active * Complex.I * ((2 : ℂ) ^ (2 * n - 1))⁻¹)) •
        (∑ yBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b)),
          rankNXYSignGen isOcc yBits • pauliStringMat (rankNXYString active yBits)) =
      ((Complex.I * Real.sin θ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ yBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b)),
          (occVirPhaseSign occ vir active * rankNXYSignGen isOcc yBits) •
            pauliStringMat (rankNXYString active yBits) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun yBits _ => ?_
    rw [smul_smul, smul_smul]
    congr 1; ring
  rw [hxy_pull]

/-- **Telescoping boundary parity identity** for arbitrary occupied mask `isOcc`: the sign
`(-1)^(|z_occ|)` of `z = adjacentZDiff b` equals the product over transition wires `m` where
`isOcc m ≠ isOcc (m + 1)`. -/
theorem rankNIZSignGen_adjacentZDiff {n : ℕ} (hn : 1 ≤ n) (isOcc : Fin (2 * n) → Bool)
    (b : Fin (2 * n - 1) → Bool) :
    rankNIZSignGen isOcc (adjacentZDiff b) =
      ∏ m : Fin (2 * n - 1),
        if (isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩) && b m then
          (-1 : ℂ) else 1 := by
  classical
  rw [rankNIZSignGen_eq_pow]
  have hpow_prod (f : Fin (2 * n) → Bool) :
      (-1 : ℂ) ^ boolWeight f = ∏ k : Fin (2 * n), if f k then (-1 : ℂ) else 1 := by
    rw [← Finset.prod_filter, Finset.prod_const, ← boolWeight_eq]
  rw [hpow_prod]
  have hfac (k : Fin (2 * n)) :
      (if (adjacentZDiff b k && isOcc k) = true then (-1 : ℂ) else 1) =
        (if (if h1 : 0 < k.val then isOcc k && b ⟨k.val - 1, by omega⟩ else false) then
          (-1 : ℂ) else 1) *
        (if (if h2 : k.val < 2 * n - 1 then isOcc k && b ⟨k.val, h2⟩ else false) then
          (-1 : ℂ) else 1) := by
    rw [adjacentZDiff_apply]
    by_cases h1 : 0 < k.val <;> by_cases h2 : k.val < 2 * n - 1
    · simp only [h1, h2, ↓reduceDIte]
      cases b ⟨k.val - 1, by omega⟩ <;> cases b ⟨k.val, h2⟩ <;> cases isOcc k <;> simp
    · simp only [h1, h2, ↓reduceDIte]
      cases b ⟨k.val - 1, by omega⟩ <;> cases isOcc k <;> simp
    · simp only [h1, h2, ↓reduceDIte]
      cases b ⟨k.val, h2⟩ <;> cases isOcc k <;> simp
    · simp only [h1, h2, ↓reduceDIte]
      cases isOcc k <;> simp
  rw [Finset.prod_congr rfl fun k _ => hfac k, Finset.prod_mul_distrib]
  have hp1 : (∏ k : Fin (2 * n),
      if (if h1 : 0 < k.val then isOcc k && b ⟨k.val - 1, by omega⟩ else false) then
        (-1 : ℂ) else 1) =
      ∏ m : Fin (2 * n - 1), if isOcc ⟨m.val + 1, by omega⟩ && b m then (-1 : ℂ) else 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))]
    have h0 : ¬(0 < (⟨0, by omega⟩ : Fin (2 * n)).val) := by simp
    simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, one_mul]
    symm
    refine Finset.prod_bij
      (fun (m : Fin (2 * n - 1)) (_ : m ∈ Finset.univ) => (⟨m.val + 1, by omega⟩ : Fin (2 * n)))
      ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_univ _⟩
    · intro m₁ _ m₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    · intro k hk
      have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun hv =>
        (Finset.mem_erase.mp hk).1 (Fin.ext hv))
      exact ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    · intro m _
      have hpos : 0 < (⟨m.val + 1, by omega⟩ : Fin (2 * n)).val := by simp
      simp only [hpos, ↓reduceDIte]
      have hm_eq : (⟨(⟨m.val + 1, by omega⟩ : Fin (2 * n)).val - 1, by omega⟩ : Fin (2 * n - 1)) =
          m := Fin.ext (by simp)
      rw [hm_eq]
  have hp2 : (∏ k : Fin (2 * n),
      if (if h2 : k.val < 2 * n - 1 then isOcc k && b ⟨k.val, h2⟩ else false) then
        (-1 : ℂ) else 1) =
      ∏ m : Fin (2 * n - 1), if isOcc ⟨m.val, by omega⟩ && b m then (-1 : ℂ) else 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _
      (Finset.mem_univ (⟨2 * n - 1, by omega⟩ : Fin (2 * n)))]
    have hlast : ¬((⟨2 * n - 1, by omega⟩ : Fin (2 * n)).val < 2 * n - 1) := by simp
    simp only [hlast, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, one_mul]
    symm
    refine Finset.prod_bij
      (fun (m : Fin (2 * n - 1)) (_ : m ∈ Finset.univ) => (⟨m.val, by omega⟩ : Fin (2 * n)))
      ?_ ?_ ?_ ?_
    · intro m _
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp; omega), Finset.mem_univ _⟩
    · intro m₁ _ m₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
    · intro k hk
      have hne : k.val ≠ 2 * n - 1 := fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv)
      exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro m _
      have hlt : (⟨m.val, by omega⟩ : Fin (2 * n)).val < 2 * n - 1 := m.isLt
      simp only [hlt, ↓reduceDIte]
  rw [hp1, hp2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  cases isOcc ⟨m.val, by omega⟩ <;> cases isOcc ⟨m.val + 1, by omega⟩ <;> cases b m <;> simp

/-- **Head-bit `XY` sign relation**: relating `rankNXYSignGen isOcc y` (where `y` flips bit `0` of
`adjacentZDiff b`) to `rankNIZSignGen isOcc (adjacentZDiff b)` up to `(-1)^((|y|-1)/2)` and the
single boundary bit `!isOcc 0`. -/
theorem rankNXYSignGen_flip0 {n : ℕ} (hn : 1 ≤ n) (isOcc : Fin (2 * n) → Bool)
    (b : Fin (2 * n - 1) → Bool) :
    let y : Fin (2 * n) → Bool :=
      fun k ↦ if k.val = 0 then !adjacentZDiff b k else adjacentZDiff b k
    rankNXYSignGen isOcc y =
      (if !isOcc ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
      (-1 : ℂ) ^ ((boolWeight y - 1) / 2) *
      rankNIZSignGen isOcc (adjacentZDiff b) := by
  classical
  intro y
  rw [rankNXYSignGen_eq_pow, rankNIZSignGen_eq_pow, pow_add]
  have hpar : (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ y t && !isOcc t) =
      (if !isOcc ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
      (-1 : ℂ) ^ boolWeight (fun t : Fin (2 * n) ↦ adjacentZDiff b t && isOcc t) := by
    have hpow_prod (f : Fin (2 * n) → Bool) :
        (-1 : ℂ) ^ boolWeight f = ∏ k : Fin (2 * n), if f k then (-1 : ℂ) else 1 := by
      rw [← Finset.prod_filter, Finset.prod_const, ← boolWeight_eq]
    rw [hpow_prod, hpow_prod]
    have hhead : (∏ k : Fin (2 * n),
          if (y k && !isOcc k) = true then (-1 : ℂ) else 1) =
        (if !isOcc ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
        ∏ k : Fin (2 * n), if (adjacentZDiff b k && !isOcc k) = true then (-1 : ℂ) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n))),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n))),
        ← mul_assoc]
      congr 1
      · have h0_eq : y ⟨0, by omega⟩ = !adjacentZDiff b ⟨0, by omega⟩ := by simp [y]
        rw [h0_eq]
        cases adjacentZDiff b ⟨0, by omega⟩ <;> cases isOcc ⟨0, by omega⟩ <;> simp
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hne : k.val ≠ 0 := fun hv => (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        simp only [y, hne, ↓reduceIte]
    have hcompl : (∏ k : Fin (2 * n),
          if (adjacentZDiff b k && !isOcc k) = true then (-1 : ℂ) else 1) =
        ∏ k : Fin (2 * n), if (adjacentZDiff b k && isOcc k) = true then (-1 : ℂ) else 1 := by
      have hsplit_p :
          (∏ k : Fin (2 * n), if (adjacentZDiff b k && !isOcc k) = true then (-1 : ℂ) else 1) =
          (∏ k : Fin (2 * n), if adjacentZDiff b k = true then (-1 : ℂ) else 1) *
          (∏ k : Fin (2 * n), if (adjacentZDiff b k && isOcc k) = true then (-1 : ℂ) else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        cases adjacentZDiff b k <;> cases isOcc k <;> simp
      have hall_one :
          (∏ k : Fin (2 * n), if adjacentZDiff b k = true then (-1 : ℂ) else 1) = 1 := by
        rw [← hpow_prod, (adjacentZDiff_even b).neg_one_pow]
      rw [hsplit_p, hall_one, one_mul]
    rw [hhead, hcompl]
  rw [hpar]; ring

end Papers.arxiv_2302_08679
