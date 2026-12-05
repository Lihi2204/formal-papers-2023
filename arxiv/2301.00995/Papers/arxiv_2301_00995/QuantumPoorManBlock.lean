module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.QuantumPoorMan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 (continued): Depth-5 unitary circuit sampling `pmmajmod_p` (Theorem 7.7)

This module constructs the shifted Gram-Schmidt block gate `pmBlockGate` (`C_{m'} U_{m', π/p}ᴴ`),
the depth-5 unitary circuit `pmSamplingCircuit` on `2m + 1` qubits, and proves Theorem 7.7
(`thm_Urot_pmmajmod_sampling`).
-/

public section

namespace Papers.arxiv_2301_00995

open Finset Matrix
open scoped Cslib.Probability.PMF Kronecker

/-! ### Theorem 7.7: Depth-5 unitary circuit sampling `pmmajmod_p` from `|0^{2m+1}⟩` -/

/-- Cyclic successor `j + 1 mod m'` on `Fin m'`. -/
@[expose] def nextFin {m' : ℕ} (j : Fin m') : Fin m' :=
  ⟨(j.1 + 1) % m', Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := j.isLt; omega))⟩

theorem prevFin_nextFin {m' : ℕ} (j : Fin m') : prevFin (nextFin j) = j := by
  have hj := j.isLt
  apply Fin.ext
  simp only [prevFin_val, nextFin]
  by_cases h : j.1 + 1 < m'
  · rw [Nat.mod_eq_of_lt h, show j.1 + 1 + m' - 1 = j.1 + m' by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  · have hjeq : j.1 + 1 = m' := by omega
    rw [hjeq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

theorem nextFin_prevFin {m' : ℕ} (j : Fin m') : nextFin (prevFin j) = j := by
  have hj := j.isLt
  apply Fin.ext
  simp only [prevFin_val, nextFin]
  by_cases h0 : j.1 = 0
  · rw [h0, zero_add]
    have hmod : (m' - 1) % m' = m' - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.sub_add_cancel (by omega : 1 ≤ m'), Nat.mod_self]
  · rw [show j.1 + m' - 1 = (j.1 - 1) + m' by omega, Nat.add_mod_right]
    have hmod : (j.1 - 1) % m' = j.1 - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.sub_add_cancel (by omega : 1 ≤ j.1), Nat.mod_eq_of_lt hj]

/-- Cyclic shift permutation `C_{m'}` on `{0,1}^{m'}` sending `x ↦ (j ↦ x (prevFin j))`. -/
@[expose] def cyclicShiftPerm (m' : ℕ) : Equiv.Perm (Fin m' → Bool) where
  toFun x j := x (prevFin j)
  invFun y j := y (nextFin j)
  left_inv x := by funext j; simp [prevFin_nextFin]
  right_inv y := by funext j; simp [nextFin_prevFin]

/-- Shifted multi-qubit non-unitary operator `C_{m'} · A_{m', θ}ᴴ`. -/
@[expose] noncomputable def shiftedMultiNuRotH (m' : ℕ) (θ : ℝ) :
    Matrix (Fin m' → Bool) (Fin m' → Bool) ℂ :=
  (Cslib.Quantum.Gate.ofPerm (cyclicShiftPerm m')).1 * (multiNuRot m' θ)ᴴ

theorem shiftedMultiNuRotH_apply (m' : ℕ) (θ : ℝ) (y z : Fin m' → Bool) :
    shiftedMultiNuRotH m' θ y z =
      ∏ j : Fin m', expPauliX (if y j then θ else 0) (y (nextFin j)) (z j) := by
  unfold shiftedMultiNuRotH
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (fun j => y (nextFin j))]
  · have hperm : (Cslib.Quantum.Gate.ofPerm (cyclicShiftPerm m')).1
        y (fun j => y (nextFin j)) = 1 := by
      rw [Cslib.Quantum.Gate.ofPerm_apply]
      have hy : y = cyclicShiftPerm m' (fun j => y (nextFin j)) := by
        funext j; simp [cyclicShiftPerm, nextFin_prevFin]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy)]
    rw [hperm, one_mul, Matrix.conjTranspose_apply, multiNuRot_apply, star_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [nextFin_prevFin]
    have hconj := congrFun
      (congrFun (expPauliX_conjTranspose (if y j then -θ else 0))
        (y (nextFin j))) (z j)
    simp only [Matrix.conjTranspose_apply] at hconj
    rw [hconj]
    have hang : -(if y j then -θ else 0) = if y j then θ else 0 := by cases y j <;> simp
    rw [hang]
  · intro w _ hw
    rw [Cslib.Quantum.Gate.ofPerm_apply]
    have hne : y ≠ cyclicShiftPerm m' w := by
      intro h; apply hw; funext j
      have := congrFun h (nextFin j); simpa [cyclicShiftPerm, prevFin_nextFin] using this.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single `m'`-qubit unitary block gate `C_{m'} · U_{m', θ}ᴴ`. -/
@[expose] noncomputable def pmBlockGate (m' : ℕ) (hm' : 0 < m') (θ : ℝ)
    (hθ : |Real.sin θ| < 1) : Cslib.Quantum.Gate m' :=
  Cslib.Quantum.Gate.ofPerm (cyclicShiftPerm m') * star (uRotGate m' hm' θ hθ)

theorem opNorm_shiftedMultiNuRotH_sub_pmBlockGate (m' : ℕ) (hm' : 0 < m') (θ : ℝ)
    (hθ : |Real.sin θ| < 1) :
    opNorm (shiftedMultiNuRotH m' θ - (pmBlockGate m' hm' θ hθ).1) ≤
      Real.sqrt ((2 : ℝ) ^ m') * |θ| ^ m' := by
  set P : Cslib.Quantum.Gate m' := Cslib.Quantum.Gate.ofPerm (cyclicShiftPerm m')
  have hfac : shiftedMultiNuRotH m' θ - (pmBlockGate m' hm' θ hθ).1 =
      P.1 * ((multiNuRot m' θ)ᴴ - (uRotGate m' hm' θ hθ).1ᴴ) := by
    simp only [shiftedMultiNuRotH, pmBlockGate, Submonoid.coe_mul, mul_sub, P]
    rfl
  have hP : opNorm P.1 ≤ 1 := by
    rw [opNorm_le_iff _ zero_le_one]
    intro v
    have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) P.1 v = Cslib.Quantum.unitaryEquiv P v := by
      ext i; simp [Cslib.Quantum.unitaryEquiv_apply]
    rw [heq, (Cslib.Quantum.unitaryEquiv P).norm_map, one_mul]
  rw [hfac]
  calc opNorm (P.1 * ((multiNuRot m' θ)ᴴ - (uRotGate m' hm' θ hθ).1ᴴ))
      ≤ opNorm P.1 * opNorm ((multiNuRot m' θ - (uRotGate m' hm' θ hθ).1)ᴴ) := by
        rw [Matrix.conjTranspose_sub]; exact opNorm_mul_le _ _
    _ ≤ 1 * opNorm (multiNuRot m' θ - (uRotGate m' hm' θ hθ).1) := by
        rw [opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right hP (opNorm_nonneg _)
    _ ≤ Real.sqrt ((2 : ℝ) ^ m') * |θ| ^ m' := by
        rw [one_mul]
        exact (fact_frobenius_operator_bound _).trans (lem_frobenius_Urot_NUrot_bound hm' hθ).2

theorem opNorm_shiftedMultiNuRotH_le_one (m' : ℕ) (hm' : 0 < m') (θ : ℝ)
    (hθ : |Real.sin θ| < 1) :
    opNorm (shiftedMultiNuRotH m' θ) ≤ 1 + Real.sqrt ((2 : ℝ) ^ m') * |θ| ^ m' := by
  set U : Cslib.Quantum.Gate m' := pmBlockGate m' hm' θ hθ
  have hU : opNorm U.1 ≤ 1 := by
    rw [opNorm_le_iff _ zero_le_one]
    intro v
    have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 v = Cslib.Quantum.unitaryEquiv U v := by
      ext i; simp [Cslib.Quantum.unitaryEquiv_apply]
    rw [heq, (Cslib.Quantum.unitaryEquiv U).norm_map, one_mul]
  have hsplit : shiftedMultiNuRotH m' θ =
      U.1 + (shiftedMultiNuRotH m' θ - U.1) := by abel
  rw [hsplit]
  exact (opNorm_add_le _ _).trans
    (add_le_add hU (opNorm_shiftedMultiNuRotH_sub_pmBlockGate m' hm' θ hθ))

/-- Embedding of block `j : Fin (m / m')` of vertex qubits into `Fin (2m + 1)`. -/
@[expose] def pmBlockEmb (m m' : ℕ) (j : Fin (m / m')) : Fin m' ↪ Fin (2 * m + 1) where
  toFun l := ⟨m + j.1 * m' + l.1, by
    have h1 : (j.1 + 1) * m' ≤ m :=
      (Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)).trans (Nat.div_mul_le_self m m')
    have := l.2; nlinarith⟩
  inj' a b hab := by
    have hval : m + j.1 * m' + a.1 = m + j.1 * m' + b.1 := congrArg Fin.val hab
    exact Fin.ext (by omega)

@[simp] theorem pmBlockEmb_val (m m' : ℕ) (j : Fin (m / m')) (l : Fin m') :
    (pmBlockEmb m m' j l).1 = m + j.1 * m' + l.1 :=
  rfl

/-- Final rotation layer on the `(2m + 1)`-qubit register: `pmBlockGate` on `m / m'` disjoint
blocks of vertex qubits and `expPauliXGate (-π/4)` on the root wire `2m`. -/
@[expose] noncomputable def pmRotLayer (m m' : ℕ) (hm' : 0 < m') (θ : ℝ)
    (hθ : |Real.sin θ| < 1) : List (Cslib.Quantum.PlacedGate (2 * m + 1)) :=
  ((List.finRange (m / m')).map fun j =>
      ⟨m', pmBlockGate m' hm' θ hθ, pmBlockEmb m m' j⟩) ++
    [⟨1, expPauliXGate (-Real.pi / 4), wireEmb ⟨2 * m, by omega⟩⟩]

theorem pmRotLayer_eq (m m' : ℕ) (hm' : 0 < m') (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    pmRotLayer m m' hm' θ hθ =
      ((List.finRange (m / m')).map fun j =>
          ⟨m', pmBlockGate m' hm' θ hθ, pmBlockEmb m m' j⟩) ++
        [⟨1, expPauliXGate (-Real.pi / 4), wireEmb ⟨2 * m, by omega⟩⟩] := rfl

theorem isValidLayer_pmRotLayer (m m' : ℕ) (hm' : 0 < m') (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (pmRotLayer m m' hm' θ hθ).Pairwise (fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) := by
  rw [pmRotLayer, List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · rw [List.pairwise_map]
    refine (List.nodup_finRange (m / m')).imp fun {i j} hij => ?_
    intro a b hab
    have hval : m + i.1 * m' + a.1 = m + j.1 * m' + b.1 := congrArg Fin.val hab
    have ha := a.2; have hb := b.2
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.1 + 1) * m' ≤ j.1 * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (j.1 + 1) * m' ≤ i.1 * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hgt)
      nlinarith
  · intro g1 hg1 g2 hg2
    rcases List.mem_map.mp hg1 with ⟨j, _, rfl⟩
    rw [List.mem_singleton] at hg2; subst hg2
    intro a b hab
    have hval : m + j.1 * m' + a.1 = 2 * m := congrArg Fin.val hab
    have h1 : (j.1 + 1) * m' ≤ m :=
      (Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)).trans (Nat.div_mul_le_self m m')
    have := a.2; nlinarith

/-- Full depth-5 unitary sampling circuit for `pmmajmod_p` starting from `|0^{2m+1}⟩`
(Theorem 7.7, `thm:Urot_pmmajmod_sampling`). -/
@[expose] noncomputable def pmSamplingCircuit (m m' : ℕ) (hm' : 0 < m') (θ : ℝ)
    (hθ : |Real.sin θ| < 1) : LayeredQuantumCircuit (2 * m + 1) where
  layers :=
    [poorManLayer1 m, poorManCnotLayer m 0, poorManCnotLayer m 1,
     poorManHLayer m, pmRotLayer m m' hm' θ hθ]
  disjoint_layers := by
    have hdisj := (poorManGHZCircuit m).disjoint_layers
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro L (rfl | rfl | rfl | rfl | rfl)
    · exact hdisj _ (by simp [poorManGHZCircuit_layers])
    · exact hdisj _ (by simp [poorManGHZCircuit_layers])
    · exact hdisj _ (by simp [poorManGHZCircuit_layers])
    · exact isValidLayer_poorManHLayer m
    · exact isValidLayer_pmRotLayer m m' hm' θ hθ

theorem pmSamplingCircuit_layers (m m' : ℕ) (hm' : 0 < m') (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (pmSamplingCircuit m m' hm' θ hθ).layers =
      [poorManLayer1 m, poorManCnotLayer m 0, poorManCnotLayer m 1,
       poorManHLayer m, pmRotLayer m m' hm' θ hθ] := rfl

theorem pmSamplingCircuit_depth (m m' : ℕ) (hm' : 0 < m') (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (pmSamplingCircuit m m' hm' θ hθ).depth = 5 := rfl

theorem pmSamplingCircuit_arityAtMost (m m' : ℕ) (hm' : 0 < m') (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (pmSamplingCircuit m m' hm' θ hθ).ArityAtMost (max 2 m') := by
  intro L hL g hg
  simp only [pmSamplingCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl
  · simp only [poorManLayer1_eq, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨_, _, rfl⟩ | rfl <;> (dsimp; omega)
  · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp; omega
  · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp; omega
  · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; dsimp; omega
  · simp only [pmRotLayer, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨_, _, rfl⟩ | rfl <;> (dsimp; omega)

/-- Block-layer operator on `Fin (2m + 1) → Bool`: identity on edges and leftover vertex wires,
`M` on each of the `m / m'` full `m'`-qubit vertex blocks, and `expPauliX (-π/4)` on root `2m`. -/
@[expose] noncomputable def pmBlockLayerOp (m m' : ℕ)
    (M : Matrix (Fin m' → Bool) (Fin m' → Bool) ℂ) :
    Matrix (Fin (2 * m + 1) → Bool) (Fin (2 * m + 1) → Bool) ℂ :=
  fun y z =>
    let py := poorManEquiv m y
    let pz := poorManEquiv m z
    if py.1 = pz.1 ∧ (∀ i : Fin m, (m / m') * m' ≤ i.1 → py.2.1 i = pz.2.1 i) then
      (∏ j : Fin (m / m'), M (y ∘ pmBlockEmb m m' j) (z ∘ pmBlockEmb m m' j)) *
        expPauliX (-Real.pi / 4) py.2.2 pz.2.2
    else 0

theorem pmBlockLayerOp_apply (m m' : ℕ)
    (M : Matrix (Fin m' → Bool) (Fin m' → Bool) ℂ) (y z : Fin (2 * m + 1) → Bool) :
    pmBlockLayerOp m m' M y z =
      let py := poorManEquiv m y
      let pz := poorManEquiv m z
      if py.1 = pz.1 ∧ (∀ i : Fin m, (m / m') * m' ≤ i.1 → py.2.1 i = pz.2.1 i) then
        (∏ j : Fin (m / m'), M (y ∘ pmBlockEmb m m' j) (z ∘ pmBlockEmb m m' j)) *
          expPauliX (-Real.pi / 4) py.2.2 pz.2.2
      else 0 := rfl

/-- Matrix of `pmRotLayer` equals `pmBlockLayerOp m m' (pmBlockGate m' hm' θ hθ)`. -/
theorem pmRotLayer_matrix_eq (m m' : ℕ) (hm' : 0 < m') (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (Cslib.Quantum.Circuit.matrix (pmRotLayer m m' hm' θ hθ)).1 =
      pmBlockLayerOp m m' (pmBlockGate m' hm' θ hθ).1 := by
  set U := pmBlockGate m' hm' θ hθ
  let Lblocks : List (Fin m' ↪ Fin (2 * m + 1)) :=
    (List.finRange (m / m')).map (pmBlockEmb m m')
  have hblocks_eq : ((List.finRange (m / m')).map fun j =>
        (⟨m', U, pmBlockEmb m m' j⟩ : Cslib.Quantum.PlacedGate (2 * m + 1))) =
      Lblocks.flatMap (Cslib.Quantum.Circuit.mapWires ·
        [⟨m', U, Function.Embedding.refl _⟩]) := by
    change _ = ((List.finRange (m / m')).map (pmBlockEmb m m')).flatMap _
    induction List.finRange (m / m') with
    | nil => rfl
    | cons a l ih =>
      simp [Cslib.Quantum.Circuit.mapWires, Cslib.Quantum.PlacedGate.mapWires, ih]
  have hpair : Lblocks.Pairwise (fun A B => ∀ a b, A a ≠ B b) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (m / m')).imp fun {i j} hij => ?_
    intro a b hab
    have hval : m + i.1 * m' + a.1 = m + j.1 * m' + b.1 := congrArg Fin.val hab
    have ha := a.2; have hb := b.2
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.1 + 1) * m' ≤ j.1 * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (j.1 + 1) * m' ≤ i.1 * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hgt)
      nlinarith
  ext y z
  rw [pmRotLayer, Cslib.Quantum.Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply,
    hblocks_eq]
  set w0 : Fin (2 * m + 1) → Bool := Function.update y ⟨2 * m, by omega⟩ (z ⟨2 * m, by omega⟩)
  rw [Finset.sum_eq_single w0]
  · have hlast : (Cslib.Quantum.Circuit.matrix
        [⟨1, expPauliXGate (-Real.pi / 4), wireEmb ⟨2 * m, by omega⟩⟩]).1 y w0 =
        expPauliX (-Real.pi / 4) (poorManEquiv m y).2.2 (poorManEquiv m z).2.2 := by
      simp only [Cslib.Quantum.Circuit.matrix, one_mul, Cslib.Quantum.PlacedGate.matrix_apply]
      have hag : ∀ j : Fin (2 * m + 1),
          (¬ ∃ i : Fin 1, wireEmb ⟨2 * m, by omega⟩ i = j) → y j = w0 j := by
        intro j hj
        have hjne : j ≠ ⟨2 * m, by omega⟩ := fun h => hj ⟨0, h.symm⟩
        simp [w0, hjne]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hag)]
      simp only [expPauliXGate_coe, Matrix.submatrix_apply, Equiv.funUnique_apply,
        Function.comp_apply, poorManEquiv_apply, w0]
      change expPauliX (-Real.pi / 4) (y ⟨2 * m, by omega⟩)
        (Function.update y ⟨2 * m, by omega⟩ (z ⟨2 * m, by omega⟩) ⟨2 * m, by omega⟩) = _
      simp [Function.update_self]
    rw [hlast, Cslib.Quantum.Circuit.matrix_flatMap_mapWires _ Lblocks hpair]
    have hcond : (∀ j : Fin (2 * m + 1),
        (∀ e ∈ Lblocks, ∀ i : Fin m', e i ≠ j) → w0 j = z j) ↔
        ((poorManEquiv m y).1 = (poorManEquiv m z).1 ∧
          ∀ i : Fin m, (m / m') * m' ≤ i.1 →
            (poorManEquiv m y).2.1 i = (poorManEquiv m z).2.1 i) := by
      constructor
      · intro h
        refine ⟨funext fun i => ?_, fun i hi => ?_⟩
        · have hne : (⟨i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ := by
            intro heq; have hval : i.1 = 2 * m := congrArg Fin.val heq; omega
          have hnot : ∀ e ∈ Lblocks, ∀ a : Fin m', e a ≠ ⟨i.1, by omega⟩ := by
            intro e he a ha
            rcases List.mem_map.mp he with ⟨j, _, rfl⟩
            have hval : m + j.1 * m' + a.1 = i.1 := congrArg Fin.val ha
            omega
          simpa [w0, hne, poorManEquiv_apply] using h ⟨i.1, by omega⟩ hnot
        · have hne : (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ := by
            intro heq; have hval : m + i.1 = 2 * m := congrArg Fin.val heq; omega
          have hnot : ∀ e ∈ Lblocks, ∀ a : Fin m', e a ≠ ⟨m + i.1, by omega⟩ := by
            intro e he a ha
            rcases List.mem_map.mp he with ⟨j, _, rfl⟩
            have hval : m + j.1 * m' + a.1 = m + i.1 := congrArg Fin.val ha
            have hlt : j.1 * m' + a.1 < (m / m') * m' := by
              have h1 : (j.1 + 1) * m' ≤ (m / m') * m' :=
                Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)
              have := a.2; nlinarith
            omega
          simpa [w0, hne, poorManEquiv_apply] using h ⟨m + i.1, by omega⟩ hnot
      · intro ⟨h1, h2⟩ k hk
        by_cases hkr : k = ⟨2 * m, by omega⟩
        · subst hkr; simp [w0]
        · have hwk : w0 k = y k := by simp [w0, hkr]
          rw [hwk]
          by_cases hkm : k.1 < m
          · exact congrFun h1 ⟨k.1, hkm⟩
          · have hki : k.1 - m < m := by
              have : k.1 ≠ 2 * m := fun h => hkr (Fin.ext h); omega
            by_cases hblk : k.1 - m < (m / m') * m'
            · exfalso
              have hq : (k.1 - m) / m' < m / m' := Nat.div_lt_of_lt_mul (by linarith)
              apply hk (pmBlockEmb m m' ⟨(k.1 - m) / m', hq⟩)
                (List.mem_map.mpr ⟨⟨(k.1 - m) / m', hq⟩, List.mem_finRange _, rfl⟩)
                ⟨(k.1 - m) % m', Nat.mod_lt _ hm'⟩
              apply Fin.ext
              rw [pmBlockEmb_val]
              have hdiv := Nat.div_add_mod (k.1 - m) m'
              dsimp only
              rw [mul_comm] at hdiv
              omega
            · have hi := h2 ⟨k.1 - m, hki⟩ (Nat.le_of_not_lt hblk)
              have hkeq : (⟨m + (k.1 - m), by omega⟩ : Fin (2 * m + 1)) = k :=
                Fin.ext (by simp; omega)
              simpa [poorManEquiv_apply, hkeq] using hi
    simp only [pmBlockLayerOp]
    by_cases hc : ((poorManEquiv m y).1 = (poorManEquiv m z).1 ∧
        ∀ i : Fin m, (m / m') * m' ≤ i.1 →
          (poorManEquiv m y).2.1 i = (poorManEquiv m z).2.1 i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hc)),
        ite_eq_left_of_eq_true _ _ (eq_true hc), mul_comm]
      congr 1
      simp only [Lblocks, List.map_map, ← Fin.prod_univ_def]
      refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
      have hUmat : (Cslib.Quantum.Circuit.matrix [⟨m', U, Function.Embedding.refl _⟩]).1 = U.1 := by
        ext a b
        simp only [Cslib.Quantum.Circuit.matrix, one_mul, Cslib.Quantum.PlacedGate.matrix_apply]
        have htriv : ∀ k : Fin m', (¬ ∃ i : Fin m', Function.Embedding.refl _ i = k) → a k = b k :=
          fun k hk => absurd ⟨k, rfl⟩ hk
        rw [ite_eq_left_of_eq_true _ _ (eq_true htriv)]
        rfl
      have hw0_comp : w0 ∘ pmBlockEmb m m' j = y ∘ pmBlockEmb m m' j := by
        funext a
        have hne : pmBlockEmb m m' j a ≠ ⟨2 * m, by omega⟩ := by
          intro h
          have hval : m + j.1 * m' + a.1 = 2 * m := congrArg Fin.val h
          have h1 : (j.1 + 1) * m' ≤ m :=
            (Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)).trans (Nat.div_mul_le_self m m')
          have := a.2; nlinarith
        simp [w0, hne]
      change (Cslib.Quantum.Circuit.matrix [⟨m', U, Function.Embedding.refl _⟩]).1
          (w0 ∘ pmBlockEmb m m' j) (z ∘ pmBlockEmb m m' j) = _
      rw [hUmat, hw0_comp]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hcond.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hc), mul_zero]
  · intro w _ hw
    have hzero : (Cslib.Quantum.Circuit.matrix
        [⟨1, expPauliXGate (-Real.pi / 4), wireEmb ⟨2 * m, by omega⟩⟩]).1 y w *
        (Cslib.Quantum.Circuit.matrix
          (Lblocks.flatMap (Cslib.Quantum.Circuit.mapWires ·
            [⟨m', U, Function.Embedding.refl _⟩]))).1 w z = 0 := by
      by_cases hkr : w ⟨2 * m, by omega⟩ = z ⟨2 * m, by omega⟩
      · have hnot : ¬ ∀ j : Fin (2 * m + 1),
            (¬ ∃ i : Fin 1, wireEmb ⟨2 * m, by omega⟩ i = j) → y j = w j := by
          intro h; apply hw; funext j
          by_cases hj : j = ⟨2 * m, by omega⟩
          · subst hj; simp [w0, hkr]
          · have := h j (by rintro ⟨i, hi⟩; exact hj hi.symm)
            simp [w0, hj, this]
        simp only [Cslib.Quantum.Circuit.matrix, one_mul, Cslib.Quantum.PlacedGate.matrix_apply]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
      · rw [Cslib.Quantum.Circuit.matrix_flatMap_mapWires _ Lblocks hpair]
        have hnot : ¬ ∀ j : Fin (2 * m + 1),
            (∀ e ∈ Lblocks, ∀ i : Fin m', e i ≠ j) → w j = z j := by
          intro h
          apply hkr
          apply h ⟨2 * m, by omega⟩
          intro e he a ha
          rcases List.mem_map.mp he with ⟨j, _, rfl⟩
          have hval : m + j.1 * m' + a.1 = 2 * m := congrArg Fin.val ha
          have h1 : (j.1 + 1) * m' ≤ m :=
            (Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)).trans (Nat.div_mul_le_self m m')
          have := a.2; nlinarith
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
    exact hzero
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Operator-norm difference of two `pmBlockLayerOp`s via Fact 5.8
(`fact_operator_tensor_product_bound`). -/
theorem opNorm_pmBlockLayerOp_sub_le {m m' : ℕ} (hm' : 0 < m')
    (M N : Matrix (Fin m' → Bool) (Fin m' → Bool) ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : opNorm (M - N) ≤ ε) (hM : opNorm M ≤ 1) (hDε : ((m / m' : ℕ) : ℝ) * ε ≤ 1) :
    opNorm (pmBlockLayerOp m m' M - pmBlockLayerOp m m' N) ≤ 2 * ((m / m' : ℕ) : ℝ) * ε := by
  set D : ℕ := m / m'
  set r : ℕ := m - D * m'
  have hDm : D * m' ≤ m := Nat.div_mul_le_self m m'
  have hDr : D * m' + r = m := Nat.add_sub_of_le hDm
  -- Reindex Fin (2m + 1) → Bool as (Fin D → (Fin m' → Bool)) × ((Fin m → Bool) × (Fin r → Bool) ×
  -- Bool)
  let e : (Fin (2 * m + 1) → Bool) ≃
      (Fin D → Fin m' → Bool) × ((Fin m → Bool) × (Fin r → Bool) × Bool) :=
    { toFun := fun y =>
        (fun j l => y (pmBlockEmb m m' j l),
         ((poorManEquiv m y).1,
          fun t => (poorManEquiv m y).2.1 ⟨D * m' + t.1, by omega⟩,
          (poorManEquiv m y).2.2))
      invFun := fun ⟨b, d, rem, rt⟩ =>
        (poorManEquiv m).symm (d, fun i =>
          if hi : i.1 < D * m' then
            b ⟨i.1 / m', Nat.div_lt_of_lt_mul (by linarith)⟩ ⟨i.1 % m', Nat.mod_lt _ hm'⟩
          else rem ⟨i.1 - D * m', by omega⟩, rt)
      left_inv := fun y => by
        apply (poorManEquiv m).injective
        ext i
        · simp
        · simp only [Equiv.apply_symm_apply]
          split_ifs with hi
          · simp only [poorManEquiv_apply]
            have hdiv := Nat.div_add_mod i.1 m'
            rw [mul_comm] at hdiv
            congr 1; apply Fin.ext; rw [pmBlockEmb_val]; dsimp only; omega
          · exact congrArg ((poorManEquiv m y).2.1) (Fin.ext (by dsimp only; omega))
        · simp
      right_inv := fun ⟨b, d, rem, rt⟩ => by
        ext j l
        · have hlt : j.1 * m' + l.1 < D * m' := by
            have h1 : (j.1 + 1) * m' ≤ D * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)
            have := l.2; nlinarith
          have hdiv : (j.1 * m' + l.1) / m' = j.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt l.2, add_zero]
          have hmod : (j.1 * m' + l.1) % m' = l.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]
          have h1 : ¬ (pmBlockEmb m m' j l).1 < m := by rw [pmBlockEmb_val]; omega
          have h2 : (pmBlockEmb m m' j l).1 < 2 * m := by rw [pmBlockEmb_val]; omega
          have h3 : (pmBlockEmb m m' j l).1 - m = j.1 * m' + l.1 := by rw [pmBlockEmb_val]; omega
          simp only [poorManEquiv_symm_apply, h1, h2, ↓reduceDIte]
          have hlt' : (pmBlockEmb m m' j l).1 - m < D * m' := by omega
          simp only [hlt', ↓reduceDIte]
          congr 1
          · apply Fin.ext; dsimp only; rw [h3, hdiv]
          · apply Fin.ext; dsimp only; rw [h3, hmod]
        · simp
        · simp [show ¬ D * m' + j.1 < D * m' by omega]
        · simp }
  have hsub : pmBlockLayerOp m m' M - pmBlockLayerOp m m' N =
      ((tensorProdMatrix (fun _ : Fin D => M) - tensorProdMatrix (fun _ : Fin D => N)) ⊗ₖ
        ((1 : Matrix (Fin m → Bool) _ ℂ) ⊗ₖ
          ((1 : Matrix (Fin r → Bool) _ ℂ) ⊗ₖ expPauliX (-Real.pi / 4)))).submatrix e e := by
    ext y z
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, pmBlockLayerOp, tensorProdMatrix_apply, e, Equiv.coe_fn_mk]
    have hrem_iff : (∀ i : Fin m, D * m' ≤ i.1 →
          (poorManEquiv m y).2.1 i = (poorManEquiv m z).2.1 i) ↔
        (fun t : Fin r => (poorManEquiv m y).2.1 ⟨D * m' + t.1, by omega⟩) =
        (fun t : Fin r => (poorManEquiv m z).2.1 ⟨D * m' + t.1, by omega⟩) := by
      constructor
      · intro h; funext t; exact h ⟨D * m' + t.1, by omega⟩ (by dsimp only; omega)
      · intro h i hi
        have hlt : i.1 - D * m' < r := by omega
        have hi' := congrFun h ⟨i.1 - D * m', hlt⟩
        have heq : (⟨D * m' + (i.1 - D * m'), by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
        simpa [heq] using hi'
    by_cases hc : (poorManEquiv m y).1 = (poorManEquiv m z).1 ∧
        ∀ i : Fin m, (m / m') * m' ≤ i.1 → (poorManEquiv m y).2.1 i = (poorManEquiv m z).2.1 i
    · have hc2 : (fun t : Fin r => (poorManEquiv m y).2.1 ⟨D * m' + t.1, by omega⟩) =
          (fun t : Fin r => (poorManEquiv m z).2.1 ⟨D * m' + t.1, by omega⟩) :=
        hrem_iff.mp hc.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc),
        ite_eq_left_of_eq_true _ _ (eq_true hc.1), ite_eq_left_of_eq_true _ _ (eq_true hc2),
        one_mul, one_mul]
      change _ = ((∏ j : Fin D, M (y ∘ pmBlockEmb m m' j) (z ∘ pmBlockEmb m m' j)) -
        (∏ j : Fin D, N (y ∘ pmBlockEmb m m' j) (z ∘ pmBlockEmb m m' j))) * _
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc),
        sub_self]
      by_cases h1 : (poorManEquiv m y).1 = (poorManEquiv m z).1
      · have h2 : ¬ ((fun t : Fin r => (poorManEquiv m y).2.1 ⟨D * m' + t.1, by omega⟩) =
            (fun t : Fin r => (poorManEquiv m z).2.1 ⟨D * m' + t.1, by omega⟩)) :=
          fun h => hc ⟨h1, hrem_iff.mpr h⟩
        simp [h1, h2]
      · simp [h1]
  rw [hsub, opNorm_submatrix_equiv]
  have hone : ∀ {κ : Type} [Fintype κ] [DecidableEq κ], opNorm (1 : Matrix κ κ ℂ) ≤ 1 := by
    intro κ _ _; rw [opNorm_le_iff _ zero_le_one]; intro v; simp
  have hexp : opNorm (expPauliX (-Real.pi / 4)) ≤ 1 := by
    rw [opNorm_le_iff _ zero_le_one]; intro v
    have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) (expPauliX (-Real.pi / 4)) v =
        Cslib.Quantum.unitaryEquiv ⟨expPauliX (-Real.pi / 4), expPauliX_mem_unitaryGroup _⟩ v := by
      ext i; simp [Cslib.Quantum.unitaryEquiv_apply]
    rw [heq, (Cslib.Quantum.unitaryEquiv
      ⟨expPauliX (-Real.pi / 4), expPauliX_mem_unitaryGroup _⟩).norm_map, one_mul]
  have hright1 : opNorm ((1 : Matrix (Fin r → Bool) _ ℂ) ⊗ₖ expPauliX (-Real.pi / 4)) ≤ 1 :=
    (opNorm_kronecker_le _ _).trans
      ((mul_le_mul (hone (κ := Fin r → Bool)) hexp (opNorm_nonneg _) zero_le_one).trans
        (by norm_num))
  have hright : opNorm ((1 : Matrix (Fin m → Bool) _ ℂ) ⊗ₖ
      ((1 : Matrix (Fin r → Bool) _ ℂ) ⊗ₖ expPauliX (-Real.pi / 4))) ≤ 1 :=
    (opNorm_kronecker_le _ _).trans
      ((mul_le_mul (hone (κ := Fin m → Bool)) hright1 (opNorm_nonneg _) zero_le_one).trans
        (by norm_num))
  have hleft := fact_operator_tensor_product_bound (fun _ : Fin D => M) (fun _ : Fin D => N)
    hε (fun _ => hdiff) (fun _ => hM) hDε
  calc opNorm ((tensorProdMatrix (fun _ : Fin D => M) - tensorProdMatrix (fun _ : Fin D => N)) ⊗ₖ
          ((1 : Matrix (Fin m → Bool) _ ℂ) ⊗ₖ
            ((1 : Matrix (Fin r → Bool) _ ℂ) ⊗ₖ expPauliX (-Real.pi / 4))))
      ≤ opNorm (tensorProdMatrix (fun _ : Fin D => M) - tensorProdMatrix (fun _ : Fin D => N)) *
          opNorm ((1 : Matrix (Fin m → Bool) _ ℂ) ⊗ₖ
            ((1 : Matrix (Fin r → Bool) _ ℂ) ⊗ₖ expPauliX (-Real.pi / 4))) :=
        opNorm_kronecker_le _ _
    _ ≤ (2 * (D : ℝ) * ε) * 1 := mul_le_mul hleft hright (opNorm_nonneg _) (by positivity)
    _ = 2 * (D : ℝ) * ε := mul_one _

/-- Apply a within-block map `f : Fin m' → Fin m'` on each of the `m / m'` full `m'`-blocks
and leave leftover indices `≥ (m / m') * m'` fixed. -/
private def blockShiftFun (m m' : ℕ) (hm' : 0 < m') (f : Fin m' → Fin m') (i : Fin m) : Fin m :=
  if hi : i.1 < (m / m') * m' then
    ⟨(i.1 / m') * m' + (f ⟨i.1 % m', Nat.mod_lt _ hm'⟩).1, by
      have hDm : (m / m') * m' ≤ m := Nat.div_mul_le_self m m'
      have hq : i.1 / m' < m / m' := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
      have h1 : (i.1 / m' + 1) * m' ≤ (m / m') * m' :=
        Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hq)
      have h2 := (f ⟨i.1 % m', Nat.mod_lt _ hm'⟩).2
      nlinarith⟩
  else i

private theorem blockShiftFun_comp {m m' : ℕ} (hm' : 0 < m') {f g : Fin m' → Fin m'}
    (hfg : ∀ l : Fin m', g (f l) = l) (i : Fin m) :
    blockShiftFun m m' hm' g (blockShiftFun m m' hm' f i) = i := by
  by_cases hi : i.1 < (m / m') * m'
  · set j : Fin m := blockShiftFun m m' hm' f i
    have hstep1 : j.1 = (i.1 / m') * m' + (f ⟨i.1 % m', Nat.mod_lt _ hm'⟩).1 := by
      simp [j, blockShiftFun, hi]
    have hlt : j.1 < (m / m') * m' := by
      rw [hstep1]
      have hq : i.1 / m' < m / m' := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
      have h1 : (i.1 / m' + 1) * m' ≤ (m / m') * m' :=
        Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hq)
      have h2 := (f ⟨i.1 % m', Nat.mod_lt _ hm'⟩).2
      nlinarith
    apply Fin.ext
    have hstep2 : (blockShiftFun m m' hm' g j).1 =
        (j.1 / m') * m' + (g ⟨j.1 % m', Nat.mod_lt _ hm'⟩).1 := by
      simp [blockShiftFun, hlt]
    rw [hstep2]
    set l : Fin m' := ⟨i.1 % m', Nat.mod_lt _ hm'⟩
    have hdiv : j.1 / m' = i.1 / m' := by
      rw [hstep1, Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt (f l).2, add_zero]
    have hmod : j.1 % m' = (f l).1 := by
      rw [hstep1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f l).2]
    have hfin : (⟨j.1 % m', Nat.mod_lt _ hm'⟩ : Fin m') = f l :=
      Fin.ext hmod
    rw [hdiv, hfin, hfg l]
    have hdm := Nat.div_add_mod i.1 m'
    rw [mul_comm] at hdm
    exact hdm
  · have h1 : blockShiftFun m m' hm' f i = i := by simp [blockShiftFun, hi]
    rw [h1]; simp [blockShiftFun, hi]

/-- Blockwise cyclic shift permutation on `Fin m`: shifts each full `m'`-block by `nextFin`
and fixes leftover indices `≥ (m / m') * m'`. -/
private def blockShiftPerm (m m' : ℕ) (hm' : 0 < m') : Equiv.Perm (Fin m) where
  toFun := blockShiftFun m m' hm' nextFin
  invFun := blockShiftFun m m' hm' prevFin
  left_inv := blockShiftFun_comp hm' prevFin_nextFin
  right_inv := blockShiftFun_comp hm' nextFin_prevFin

/-- Exact amplitude of `pmBlockLayerOp m m' (shiftedMultiNuRotH m' θ)` applied to
`poorManHLayer m |G_m⟩`: equals `2^{-m} · (±1) · exp(i (-π/4 +
  θ S_{< Dm'}(x, d)) X) |parity(x)⟩`. -/
theorem pmBlockLayer_shiftedMultiNuRotH_apply (m m' : ℕ) (hm' : 0 < m') (θ : ℝ)
    (d x : Fin m → Bool) (b : Bool) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (pmBlockLayerOp m m' (shiftedMultiNuRotH m' θ))
        (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m))).ofLp
          ((poorManEquiv m).symm (d, x, b)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m) * phase *
          expPauliX (-Real.pi / 4 + θ *
            ((∑ i : Fin m, if i.1 < (m / m') * m' then
                (if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0)
              else 0 : ℤ) : ℝ)) b (parity x) := by
  set D : ℕ := m / m'
  have hDm : D * m' ≤ m := Nat.div_mul_le_self m m'
  let σ : Equiv.Perm (Fin m) := blockShiftPerm m m' hm'
  let x' : Fin m → Bool := fun i => x (σ i)
  have hx'_par : parity x' = parity x := by
    simp only [parity_eq, hammingWeight_eq]
    congr 1
    exact_mod_cast Equiv.sum_comp σ (fun i => (x i).toNat)
  have hx'_lt : ∀ (i : Fin m) (hi : i.1 < D * m'),
      x' i = x ⟨(i.1 / m') * m' + (nextFin (⟨i.1 % m', Nat.mod_lt _ hm'⟩ : Fin m')).1, by
        have hq : i.1 / m' < D := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
        have h1 : (i.1 / m' + 1) * m' ≤ D * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hq)
        have := (nextFin (⟨i.1 % m', Nat.mod_lt _ hm'⟩ : Fin m')).2; nlinarith⟩ := by
    intro i hi
    have hi' : i.1 < (m / m') * m' := hi
    simp [x', σ, blockShiftPerm, blockShiftFun, hi']
  have hx'_ge : ∀ i : Fin m, ¬ i.1 < D * m' → x' i = x i := by
    intro i hi
    have hi' : ¬ i.1 < (m / m') * m' := hi
    simp [x', σ, blockShiftPerm, blockShiftFun, hi']
  refine ⟨∏ i : Fin m, if x' i && treePathParity d i then (-1 : ℂ) else 1, ?_, ?_⟩
  · rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by cases x' i <;> cases treePathParity d i <;> simp
  · simp only [toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (poorManEquiv m).symm]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single d]
    · have hinner : ∀ z : Fin m → Bool,
          ∑ c : Bool, pmBlockLayerOp m m' (shiftedMultiNuRotH m' θ)
              ((poorManEquiv m).symm (d, x, b)) ((poorManEquiv m).symm (d, z, c)) *
            (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m)).ofLp
              ((poorManEquiv m).symm (d, z, c)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m) *
            ((∏ i : Fin m, expPauliX (if i.1 < D * m' ∧ x i then θ else 0) (x' i) (z i) *
              (if z i && treePathParity d i then (-1 : ℂ) else 1)) *
              expPauliX (-Real.pi / 4) b (parity z)) := by
        intro z
        simp_rw [eval_poorManHLayer_poorManGHZState]
        rw [Finset.sum_eq_single (parity z)]
        · simp only [↓reduceIte, pmBlockLayerOp, Equiv.apply_symm_apply, true_and]
          by_cases hrem : ∀ i : Fin m, (m / m') * m' ≤ i.1 → x i = z i
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hrem)]
            have hprod_blocks :
                ∏ j : Fin D, shiftedMultiNuRotH m' θ
                  (((poorManEquiv m).symm (d, x, b)) ∘ pmBlockEmb m m' j)
                  (((poorManEquiv m).symm (d, z, parity z)) ∘ pmBlockEmb m m' j) =
                ∏ i : Fin m, expPauliX (if i.1 < D * m' ∧ x i then θ else 0) (x' i) (z i) := by
              simp_rw [shiftedMultiNuRotH_apply]
              rw [← Fintype.prod_prod_type']
              -- Split Fin m into < D * m' and ≥ D * m'
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
                (fun i : Fin m => i.1 < D * m')]
              have hrem_one : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < D * m'),
                  expPauliX (if i.1 < D * m' ∧ x i then θ else 0) (x' i) (z i) = 1 := by
                refine Finset.prod_eq_one fun i hi => ?_
                have hnot : ¬ i.1 < D * m' := (Finset.mem_filter.mp hi).2
                have hge : D * m' ≤ i.1 := Nat.le_of_not_lt hnot
                have hxz : x' i = z i := by rw [hx'_ge i hnot, hrem i hge]
                simp [hnot, hxz, expPauliX_apply]
              rw [hrem_one, mul_one]
              refine Finset.prod_bij (fun p _ =>
                (⟨p.1.1 * m' + p.2.1, by
                  have h1 : (p.1.1 + 1) * m' ≤ D * m' :=
                    Nat.mul_le_mul_right m' (Nat.succ_le_of_lt p.1.2)
                  have := p.2.2; nlinarith⟩ : Fin m)) ?_ ?_ ?_ ?_
              · intro ⟨j, l⟩ _
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have h1 : (j.1 + 1) * m' ≤ D * m' :=
                  Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)
                have := l.2; nlinarith
              · intro ⟨j1, l1⟩ _ ⟨j2, l2⟩ _ heq
                have hv : j1.1 * m' + l1.1 = j2.1 * m' + l2.1 := congrArg Fin.val heq
                have hdiv1 : (j1.1 * m' + l1.1) / m' = j1.1 := by
                  rw [Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt l1.2, add_zero]
                have hdiv2 : (j2.1 * m' + l2.1) / m' = j2.1 := by
                  rw [Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt l2.2, add_zero]
                have hmod1 : (j1.1 * m' + l1.1) % m' = l1.1 := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l1.2]
                have hmod2 : (j2.1 * m' + l2.1) % m' = l2.1 := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l2.2]
                exact Prod.ext (Fin.ext (by rw [← hdiv1, ← hdiv2, hv]))
                  (Fin.ext (by rw [← hmod1, ← hmod2, hv]))
              · intro i hi
                have hlt : i.1 < D * m' := (Finset.mem_filter.mp hi).2
                refine ⟨(⟨i.1 / m', Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩,
                  ⟨i.1 % m', Nat.mod_lt _ hm'⟩), Finset.mem_univ _, ?_⟩
                apply Fin.ext; simp only [Nat.div_add_mod']
              · intro ⟨j, l⟩ _
                have hlt : j.1 * m' + l.1 < D * m' := by
                  have h1 : (j.1 + 1) * m' ≤ D * m' :=
                    Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)
                  have := l.2; nlinarith
                have hdiv : (j.1 * m' + l.1) / m' = j.1 := by
                  rw [Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt l.2, add_zero]
                have hmod : (j.1 * m' + l.1) % m' = l.1 := by
                  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]
                have heval : ∀ (u : Fin m → Bool) (r : Bool) (k : Fin m'),
                    ((poorManEquiv m).symm (d, u, r) ∘ pmBlockEmb m m' j) k =
                      u ⟨j.1 * m' + k.1, by
                        have h1' : (j.1 + 1) * m' ≤ D * m' :=
                          Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)
                        have := k.2; nlinarith⟩ := by
                  intro u r k
                  have hlt1 : ¬ (pmBlockEmb m m' j k).1 < m := by rw [pmBlockEmb_val]; omega
                  have hlt2 : (pmBlockEmb m m' j k).1 < 2 * m := by
                    rw [pmBlockEmb_val]
                    have h1' : (j.1 + 1) * m' ≤ D * m' :=
                      Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)
                    have := k.2; nlinarith
                  simp only [Function.comp_apply, poorManEquiv_symm_apply,
                    hlt1, hlt2, ↓reduceDIte]
                  congr 1; apply Fin.ext; simp [pmBlockEmb_val]; omega
                have h1 := heval x b l
                have h2 : ((poorManEquiv m).symm (d, x, b) ∘ pmBlockEmb m m' j) (nextFin l) =
                    x' ⟨j.1 * m' + l.1, by omega⟩ := by
                  rw [heval x b (nextFin l), hx'_lt ⟨j.1 * m' + l.1, by omega⟩ hlt]
                  congr 1; apply Fin.ext; dsimp only; rw [hdiv]
                  have hfl : (⟨(j.1 * m' + l.1) % m', Nat.mod_lt _ hm'⟩ : Fin m') = l :=
                    Fin.ext hmod
                  rw [hfl]
                have h3 := heval z (parity z) l
                rw [h1, h2, h3]; simp [hlt]
            rw [hprod_blocks, Finset.prod_mul_distrib]; ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hrem), zero_mul]
            push Not at hrem
            obtain ⟨i, hi, hne⟩ := hrem
            have hnot : ¬ i.1 < D * m' := Nat.not_lt.mpr hi
            have hzero : ∏ k : Fin m, expPauliX (if k.1 < D * m' ∧ x k then θ else 0) (x' k) (z k) *
                (if z k && treePathParity d k then (-1 : ℂ) else 1) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              have hx'i : x' i = x i := hx'_ge i hnot
              simp [hnot, hx'i, expPauliX_apply, hne]
            rw [hzero]; simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, ← Finset.mul_sum]
      rw [sum_prod_expPauliX_sign (fun i => if i.1 < D * m' ∧ x i then θ else 0)
        (treePathParity d) x' (-Real.pi / 4) b, hx'_par]
      have hsum : ∑ i : Fin m,
          (if treePathParity d i then -(if i.1 < D * m' ∧ x i then θ else 0)
           else (if i.1 < D * m' ∧ x i then θ else 0)) =
          θ * ((∑ i : Fin m, if i.1 < D * m' then
            (if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0) else 0 : ℤ) : ℝ) := by
        push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i.1 < D * m'
        · cases x i <;> cases treePathParity d i <;> simp [hlt]
        · simp [hlt]
      rw [hsum]; ring
    · intro d' _ hd'
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c _ => ?_
      simp [pmBlockLayerOp, hd'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Theorem 7.7 (`thm:Urot_pmmajmod_sampling`):
`pmSamplingCircuit m m' hm' (π / p) hθ` is a depth-5 quantum circuit of arity `≤ max 2 m'`
acting on `|0^{2m+1}⟩` whose measurement distribution is within TVD
`1/2 - 1/π + (1/2 + m' π) / p + 4 (m / m') 2^{m'/2} (π / p)^{m'} + 2 exp(-m/8) +
2 √p exp(-m / (4 p²))` of `targetDist (pmmajmod p)` whenever
`(m / m') 2^{m'/2} (π / p)^{m'} ≤ 1`. -/
theorem thm_Urot_pmmajmod_sampling {m m' p : ℕ} (hm' : 0 < m') (hp : Nat.Prime p)
    (hodd : p % 2 = 1) (hp_gt : 4 ≤ p)
    (hsmall : ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi / (p : ℝ)) ^ m') ≤ 1) :
    let θ : ℝ := Real.pi / (p : ℝ)
    have hθ : |Real.sin θ| < 1 := by
      have hpos : 0 < θ := by positivity
      have hlt : θ < Real.pi / 2 := by
        have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
        exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hp2
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith)),
        ← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hlt
    (pmSamplingCircuit m m' hm' θ hθ).depth = 5 ∧
    (pmSamplingCircuit m m' hm' θ hθ).ArityAtMost (max 2 m') ∧
    tvd ((pmSamplingCircuit m m' hm' θ hθ).measureState
          (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
        (targetDist (pmmajmod p (m := m))) ≤
      1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) + (m' : ℝ) * Real.pi / (p : ℝ) +
        4 * ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi / (p : ℝ)) ^ m') +
        2 * Real.exp (-(m : ℝ) / 8) +
        2 * Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
  intro θ hθ
  refine ⟨pmSamplingCircuit_depth m m' hm' θ hθ, pmSamplingCircuit_arityAtMost m m' hm' θ hθ, ?_⟩
  have hnorm_sq_X : ∀ (α : ℝ) (b c : Bool),
      ‖expPauliX α b c‖ ^ 2 = if b = c then Real.cos α ^ 2 else Real.sin α ^ 2 := by
    intro α b c
    cases b <;> cases c <;>
      simp only [expPauliX_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2m_norm : (‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m)‖ : ℝ) ^ 2 = ((2 : ℝ) ^ (2 * m))⁻¹ := by
    rw [norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow, ← pow_mul,
      mul_comm (2 * m) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  set ψH := Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m)
  have hψH_norm : ‖ψH‖ = 1 := by
    rw [Cslib.Quantum.Circuit.norm_eval, norm_poorManGHZState]
  set ψU := (pmSamplingCircuit m m' hm' θ hθ).eval (Cslib.Quantum.ket (fun _ => false))
  have hψU_eq : ψU = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (pmBlockLayerOp m m' (pmBlockGate m' hm' θ hθ).1) ψH := by
    have hsplit : (pmSamplingCircuit m m' hm' θ hθ).eval (Cslib.Quantum.ket (fun _ => false)) =
        Cslib.Quantum.Circuit.eval (pmRotLayer m m' hm' θ hθ) ψH := by
      have hprep := (thm_Binary_Tree_Poor_Man_Construction m).2.2
      simp only [LayeredQuantumCircuit.eval_eq, LayeredQuantumCircuit.toCircuit_eq,
        pmSamplingCircuit,
        poorManGHZCircuit_layers, List.flatten_cons, List.flatten_nil, List.append_nil,
        Cslib.Quantum.Circuit.eval_append] at hprep ⊢
      rw [hprep]
    dsimp only [ψU]
    rw [hsplit]
    ext y
    simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, pmRotLayer_matrix_eq,
      toEuclideanCLM_ofLp]
  have hψU_norm : ‖ψU‖ = 1 := by
    simp only [ψU, LayeredQuantumCircuit.eval_eq, Cslib.Quantum.Circuit.norm_eval,
      Cslib.Quantum.norm_ket]
  set ψA := Matrix.toEuclideanCLM (𝕜 := ℂ) (pmBlockLayerOp m m' (shiftedMultiNuRotH m' θ)) ψH
  have hψA_norm : ‖ψA‖ = 1 := by
    have hsq : ‖ψA‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (poorManEquiv m).symm]
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ (d x : Fin m → Bool),
          ∑ b : Bool, ‖ψA.ofLp ((poorManEquiv m).symm (d, x, b))‖ ^ 2 =
          ((2 : ℝ) ^ (2 * m))⁻¹ := by
        intro d x
        set S : ℤ := ∑ i : Fin m, if i.1 < (m / m') * m' then
          (if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0) else 0
        have hterm : ∀ b : Bool,
            ‖ψA.ofLp ((poorManEquiv m).symm (d, x, b))‖ ^ 2 =
            ((2 : ℝ) ^ (2 * m))⁻¹ *
              (if b = parity x then Real.cos (-Real.pi / 4 + θ * (S : ℝ)) ^ 2
               else Real.sin (-Real.pi / 4 + θ * (S : ℝ)) ^ 2) := by
          intro b
          obtain ⟨ph, hph, heq⟩ := pmBlockLayer_shiftedMultiNuRotH_apply m m' hm' θ d x b
          dsimp only [ψA]
          rw [heq, norm_mul, norm_mul, hph, mul_one, mul_pow, h2m_norm, hnorm_sq_X]
        simp_rw [hterm, Fintype.sum_bool]
        cases parity x <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
        · rw [← mul_add, add_comm, Real.cos_sq_add_sin_sq, mul_one]
        · rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [show 2 * m = m + m by omega, pow_add, mul_inv]
      have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hpos]
    nlinarith [norm_nonneg ψA]
  -- Step 1: TVD(ψU, ψA) ≤ 4 * (m / m') * √(2^m') * θ^m'
  have hstep1 : tvd ((pmSamplingCircuit m m' hm' θ hθ).measureState
        (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
      (Cslib.Quantum.measure ψA hψA_norm) ≤
      4 * ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * θ ^ m') := by
    have hmeas_eq : (pmSamplingCircuit m m' hm' θ hθ).measureState
        (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _) =
        Cslib.Quantum.measure ψU hψU_norm := rfl
    rw [hmeas_eq]
    have htvd := tvd_measure_le_two_mul_norm_sub ψU ψA hψU_norm hψA_norm
    have hdiff_vec : ψU - ψA = Matrix.toEuclideanCLM (𝕜 := ℂ)
        (pmBlockLayerOp m m' (pmBlockGate m' hm' θ hθ).1 -
         pmBlockLayerOp m m' (shiftedMultiNuRotH m' θ)) ψH := by
      rw [hψU_eq, map_sub]; rfl
    have hU1 : opNorm (pmBlockGate m' hm' θ hθ).1 ≤ 1 := by
      rw [opNorm_le_iff _ zero_le_one]; intro v
      have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) (pmBlockGate m' hm' θ hθ).1 v =
          Cslib.Quantum.unitaryEquiv (pmBlockGate m' hm' θ hθ) v := by
        ext i; simp [Cslib.Quantum.unitaryEquiv_apply]
      rw [heq, (Cslib.Quantum.unitaryEquiv (pmBlockGate m' hm' θ hθ)).norm_map, one_mul]
    have hdiff_op : opNorm ((pmBlockGate m' hm' θ hθ).1 - shiftedMultiNuRotH m' θ) ≤
        Real.sqrt ((2 : ℝ) ^ m') * θ ^ m' := by
      have hneg : (pmBlockGate m' hm' θ hθ).1 - shiftedMultiNuRotH m' θ =
          -(shiftedMultiNuRotH m' θ - (pmBlockGate m' hm' θ hθ).1) := by abel
      have hnorm_eq : opNorm ((pmBlockGate m' hm' θ hθ).1 - shiftedMultiNuRotH m' θ) =
          opNorm (shiftedMultiNuRotH m' θ - (pmBlockGate m' hm' θ hθ).1) := by
        rw [hneg]; simp only [opNorm_eq, map_neg, norm_neg]
      rw [hnorm_eq]
      have hθ0 : 0 ≤ θ := by positivity
      simpa [abs_of_nonneg hθ0] using opNorm_shiftedMultiNuRotH_sub_pmBlockGate m' hm' θ hθ
    have hblock := opNorm_pmBlockLayerOp_sub_le (m := m) hm'
      (pmBlockGate m' hm' θ hθ).1 (shiftedMultiNuRotH m' θ)
      (by positivity) hdiff_op hU1 hsmall
    have hnorm : ‖ψU - ψA‖ ≤ 2 * ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * θ ^ m') := by
      rw [hdiff_vec]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) _ ψH‖
          ≤ opNorm _ * ‖ψH‖ := norm_mulVec_le_opNorm _ ψH
        _ ≤ (2 * ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * θ ^ m')) * 1 := by
            rw [hψH_norm]; exact mul_le_mul_of_nonneg_right hblock zero_le_one
        _ = 2 * ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * θ ^ m') := mul_one _
    linarith
  -- Step 2: TVD(ψA, idealPoorManState) ≤ m' * θ (at most m % m' < m' leftover vertex qubits)
  have hstep2 : tvd (Cslib.Quantum.measure ψA hψA_norm)
      (Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ)) ≤
      (m' : ℝ) * θ := by
    rw [tvd_eq_half_sum, ← Equiv.sum_comp (poorManEquiv m).symm]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (d x : Fin m → Bool),
        ∑ b : Bool,
          |(Cslib.Quantum.measure ψA hψA_norm ((poorManEquiv m).symm (d, x, b))).toReal -
            (Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ)
              ((poorManEquiv m).symm (d, x, b))).toReal| ≤
        2 * ((2 : ℝ) ^ (2 * m))⁻¹ * ((m' : ℝ) * θ) := by
      intro d x
      set S₁ : ℤ := ∑ i : Fin m, if i.1 < (m / m') * m' then
        (if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0) else 0
      set S₂ : ℤ := pmmajmodSum x d
      have hdiff_S : |((S₁ : ℝ) - (S₂ : ℝ))| ≤ (m' : ℝ) := by
        have hsub : S₂ - S₁ = ∑ i : Fin m, if ¬ i.1 < (m / m') * m' then
            (if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0) else 0 := by
          have hS2 : S₂ = ∑ i : Fin m, (if i.1 < (m / m') * m' then
                (if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0) else 0) +
              ∑ i : Fin m, (if ¬ i.1 < (m / m') * m' then
                (if x i then (if treePathParity d i then (-1 : ℤ) else 1) else 0) else 0) := by
            change pmmajmodSum x d = _
            simp only [pmmajmodSum_eq]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          rw [hS2]; ring
        have habs : |((S₂ - S₁ : ℤ) : ℝ)| ≤ (m' : ℝ) := by
          rw [hsub]; push_cast
          calc |∑ i : Fin m, if ¬ i.1 < (m / m') * m' then
                  (if x i then (if treePathParity d i then (-1 : ℝ) else 1) else 0)
                else 0|
              ≤ ∑ i : Fin m, |if ¬ i.1 < (m / m') * m' then
                  (if x i then (if treePathParity d i then (-1 : ℝ) else 1) else 0)
                else 0| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin m, (if ¬ i.1 < (m / m') * m' then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs <;> norm_num
            _ = ((Finset.univ.filter fun i : Fin m => ¬ i.1 < (m / m') * m').card : ℝ) := by
                rw [Finset.sum_boole]
            _ ≤ (m' : ℝ) := by
                have hcard : (Finset.univ.filter fun i : Fin m => ¬ i.1 < (m / m') * m').card ≤
                    m - (m / m') * m' := by
                  have hsub' : (Finset.univ.filter fun i : Fin m => ¬ i.1 < (m / m') * m').image
                      Fin.val ⊆ Finset.Ico ((m / m') * m') m := by
                    intro k hk
                    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
                    have h1 := (Finset.mem_filter.mp hi).2
                    simp only [Finset.mem_Ico]; exact ⟨Nat.le_of_not_lt h1, i.2⟩
                  rw [← Finset.card_image_of_injective _ Fin.val_injective]
                  exact (Finset.card_le_card hsub').trans (by rw [Nat.card_Ico])
                have hrem : m - (m / m') * m' < m' := by
                  have hdiv := Nat.div_add_mod m m'
                  have hmod := Nat.mod_lt m hm'
                  rw [mul_comm] at hdiv
                  omega
                exact_mod_cast (hcard.trans hrem.le)
        rw [abs_sub_comm]; simpa using habs
      set u : ℝ := -Real.pi / 4 + θ * (S₁ : ℝ)
      set v : ℝ := -Real.pi / 4 + θ * (S₂ : ℝ)
      have huv : |u - v| ≤ (m' : ℝ) * θ := by
        rw [show u - v = θ * ((S₁ : ℝ) - (S₂ : ℝ)) by simp only [u, v]; ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ θ), mul_comm]
        exact mul_le_mul_of_nonneg_right hdiff_S (by positivity)
      have hcos_lip : |Real.cos u ^ 2 - Real.cos v ^ 2| ≤ |u - v| := by
        have h1 : Real.cos u ^ 2 - Real.cos v ^ 2 = (Real.cos (2 * u) - Real.cos (2 * v)) / 2 := by
          linarith [Real.cos_two_mul u, Real.cos_two_mul v]
        rw [h1, Real.cos_sub_cos,
          show (2 * u + 2 * v) / 2 = u + v by ring,
          show (2 * u - 2 * v) / 2 = u - v by ring,
          show -2 * Real.sin (u + v) * Real.sin (u - v) / 2 =
            -(Real.sin (u + v) * Real.sin (u - v)) by ring,
          abs_neg, abs_mul]
        have habs_sin : ∀ t : ℝ, |Real.sin t| ≤ |t| := fun t => by
          have hpos : ∀ s : ℝ, 0 ≤ s → |Real.sin s| ≤ s := fun s hs => by
            refine abs_le.mpr ⟨?_, Real.sin_le hs⟩
            by_cases hpi : s ≤ Real.pi
            · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hs hpi]
            · linarith [Real.neg_one_le_sin s, Real.two_le_pi]
          rcases le_total 0 t with ht | ht
          · rw [abs_of_nonneg ht]; exact hpos t ht
          · rw [abs_of_nonpos ht, ← abs_neg, ← Real.sin_neg]; exact hpos (-t) (by linarith)
        calc |Real.sin (u + v)| * |Real.sin (u - v)|
            ≤ 1 * |u - v| :=
              mul_le_mul (Real.abs_sin_le_one _) (habs_sin _) (abs_nonneg _) zero_le_one
          _ = |u - v| := one_mul _
      have hphase : ‖∏ i : Fin m, (if x i && treePathParity d i then (-1 : ℂ) else 1)‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun i _ => by cases x i <;> cases treePathParity d i <;> simp
      have hampA (b : Bool) :
          (Cslib.Quantum.measure ψA hψA_norm ((poorManEquiv m).symm (d, x, b))).toReal =
          ((2 : ℝ) ^ (2 * m))⁻¹ * (if b = parity x then Real.cos u ^ 2 else Real.sin u ^ 2) := by
        obtain ⟨ph, hph, heq⟩ := pmBlockLayer_shiftedMultiNuRotH_apply m m' hm' θ d x b
        rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
        dsimp only [ψA]
        rw [heq, norm_mul, norm_mul, hph, mul_one, mul_pow, h2m_norm, hnorm_sq_X]
      have hampI (b : Bool) :
          (Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ)
            ((poorManEquiv m).symm (d, x, b))).toReal =
          ((2 : ℝ) ^ (2 * m))⁻¹ * (if b = parity x then Real.cos v ^ 2 else Real.sin v ^ 2) := by
        rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _),
          idealPoorManState_apply, norm_mul, norm_mul, hphase, mul_one, mul_pow, h2m_norm,
          hnorm_sq_X]
      rw [Fintype.sum_bool, hampA true, hampA false, hampI true, hampI false]
      have hsin_eq : Real.sin u ^ 2 - Real.sin v ^ 2 = -(Real.cos u ^ 2 - Real.cos v ^ 2) := by
        linarith [Real.cos_sq_add_sin_sq u, Real.cos_sq_add_sin_sq v]
      have hp0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * m))⁻¹ := by positivity
      have hlip := hcos_lip.trans huv
      cases parity x <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      · rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hp0, hsin_eq, abs_neg]
        nlinarith
      · rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hp0, hsin_eq, abs_neg]
        nlinarith
    calc (1 / 2 : ℝ) * ∑ d : Fin m → Bool, ∑ x : Fin m → Bool, ∑ b : Bool,
            |(Cslib.Quantum.measure ψA hψA_norm ((poorManEquiv m).symm (d, x, b))).toReal -
              (Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ)
                ((poorManEquiv m).symm (d, x, b))).toReal|
        ≤ (1 / 2 : ℝ) * ∑ _d : Fin m → Bool, ∑ _x : Fin m → Bool,
            (2 * ((2 : ℝ) ^ (2 * m))⁻¹ * ((m' : ℝ) * θ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun x _ => hinner d x) (by norm_num)
      _ = (m' : ℝ) * θ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rw [show 2 * m = m + m by omega, pow_add, mul_inv]
          have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hpos]
  -- Step 3: combine via triangle inequality with Theorem 7.5
  have hstep3 := thm_pmmajmod_ideal_sampling (m := m) hp hodd
  have htri1 := dist_triangle
    ((pmSamplingCircuit m m' hm' θ hθ).measureState
      (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
    (Cslib.Quantum.measure ψA hψA_norm)
    (targetDist (pmmajmod p (m := m)))
  have htri2 := dist_triangle
    (Cslib.Quantum.measure ψA hψA_norm)
    (Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ))
    (targetDist (pmmajmod p (m := m)))
  have hmt : (m' : ℝ) * θ = (m' : ℝ) * Real.pi / (p : ℝ) := by simp only [θ]; ring
  linarith [htri1, htri2, hstep1, hstep2, hstep3, hmt]


end Papers.arxiv_2301_00995
