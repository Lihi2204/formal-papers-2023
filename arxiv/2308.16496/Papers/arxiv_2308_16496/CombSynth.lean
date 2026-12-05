module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewan Murphy, Aleks Kissinger, "Global
   Synthesis of CNOT Circuits with Holes", arXiv:2308.16496, https://arxiv.org/abs/2308.16496,
   DOI: https://doi.org/10.4204/EPTCS.384.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16496.RowCol
public import Papers.arxiv_2308_16496.CombDecompose

/-!
# CombSynth (Algorithm 4), End-to-End Circuit Routing, and Worked Examples

Formalizes Section 3 (`sec:combsynth`) and Algorithm 4 (`alg:combsynth`) of Ewan Murphy and
Aleks Kissinger, *Global Synthesis of CNOT Circuits with Holes* (`arXiv:2308.16496`,
DOI `10.4204/EPTCS.384.5`), together with the end-to-end routing pipeline
(Algorithm 3 → Algorithm 4 → Algorithm 2), the worked `8 × 8` comb reduction from
Figures 6–7 (`fig:submatrixgen`, `fig:submatrixrowop`), and a concrete non-complete topology
routing witness on the 4-qubit path graph `P₄`.

## Main definitions

* `Papers.arxiv_2308_16496.IsAvailable`, `Papers.arxiv_2308_16496.IsExtractible`,
  `Papers.arxiv_2308_16496.subMatrix`: available/extractible temporal qubits and the
  `L × T` active-row submatrix (Section 3, lines 664–682).
* `Papers.arxiv_2308_16496.IsCombParityMatrix`: layered block-factorization invariant for the
  parity matrix of a schedule-respecting CNOT comb.
* `Papers.arxiv_2308_16496.combSynth`: Algorithm 4 (`alg:combsynth`), resynthesizing a CNOT
  comb onto a connected topology graph `G`.
* `Papers.arxiv_2308_16496.routeCircuit`: end-to-end routing of an arbitrary mixed circuit
  (CNOT + arbitrary 1-qubit gates) onto any connected topology `G`.

## Main results

* `Papers.arxiv_2308_16496.isAvailable_iff_mem_temporalAt`,
  `Papers.arxiv_2308_16496.temporalAt_chain`: `temporalAt L rsched u` is the unique available
  temporal qubit at the end of the maximal transitive hole chain starting at `u`.
* `Papers.arxiv_2308_16496.exists_extractible_of_combDecompose`: for any comb obtained from
  Algorithm 3 with at least one hole, the latest cut-out temporal qubit is extractible.
* `Papers.arxiv_2308_16496.combSynth_parityMatrix`,
  `Papers.arxiv_2308_16496.combSynth_isComb`,
  `Papers.arxiv_2308_16496.combSynth_respectsLogicalTopology`,
  `Papers.arxiv_2308_16496.combSynth_plugged_correct`: complete soundness of Algorithm 4 —
  preserves parity matrix, comb validity, and quantum unitary under *every* plugging map `p`
  while respecting `G`.
* `Papers.arxiv_2308_16496.routeCircuit_respectsTopology`,
  `Papers.arxiv_2308_16496.routeCircuit_matrix`,
  `Papers.arxiv_2308_16496.routeCircuit_eval`: end-to-end soundness of routing arbitrary mixed
  circuits onto any connected topology `G`.
* `Papers.arxiv_2308_16496.fig6_submatrix`,
  `Papers.arxiv_2308_16496.fig7_combSynth_reduction`,
  `Papers.arxiv_2308_16496.fig7_isComb`: formal verification of the Section 3 worked example.
* `Papers.arxiv_2308_16496.path4_routing_witness`: concrete non-vacuity witness routing a
  non-local mixed circuit onto the non-complete 4-qubit path graph `P₄`.
-/

public section

namespace Papers.arxiv_2308_16496

open Cslib.Quantum Matrix Finset

/-! ### Available and Extractible Temporal Qubits (Section 3, lines 664–682) -/

/-- A temporal qubit `q` is *available* with respect to hole list `H` if there is no `q'` with
`(q, q') ∈ H` (Section 3, line 664). -/
def IsAvailable (H : List (ℕ × ℕ)) (q : ℕ) : Prop :=
  ∀ q' : ℕ, (q, q') ∉ H

/-- A temporal qubit `e : Fin T` is *extractible* from parity matrix `P` under hole set `H` if `e`
is available and row operations restricted to available temporal qubits can reduce row `e` and
column `e` of `P` to the standard unit vector `e_e` (Section 3, line 664). -/
def IsExtractible {T : ℕ} (H : List (ℕ × ℕ)) (P : Matrix (Fin T) (Fin T) (ZMod 2))
    (e : Fin T) : Prop :=
  IsAvailable H e.1 ∧
    ∃ ops : CnotCircuit T,
      (∀ g ∈ ops, IsAvailable H g.ctrl.1 ∧ IsAvailable H g.target.1) ∧
      (∀ j : Fin T, (ops.parityMatrix * P) e j = if e = j then 1 else 0) ∧
      (∀ i : Fin T, (ops.parityMatrix * P) i e = if i = e then 1 else 0)

/-- The `L × T` rectangular submatrix `P'` with columns matching `P` and rows indexed by the
active temporal qubits `t(q)` for `q : Fin L` (Algorithm 4 Step 4 & Figure 6). -/
def subMatrix {L T : ℕ} (t : Fin L → Fin T) (P : Matrix (Fin T) (Fin T) (ZMod 2)) :
    Matrix (Fin L) (Fin T) (ZMod 2) :=
  Matrix.of fun q j => P (t q) j

theorem subMatrix_apply {L T : ℕ} (t : Fin L → Fin T) (P : Matrix (Fin T) (Fin T) (ZMod 2))
    (q : Fin L) (j : Fin T) : subMatrix t P q j = P (t q) j := by rfl

/-- Every active temporal qubit `temporalAt L rsched u` is available with respect to
`holesRev L rsched`. -/
theorem temporalAt_isAvailable (L : ℕ) (rsched : List (Fin L)) (u : Fin L) :
    IsAvailable (holesRev L rsched) (temporalAt L rsched u) := by
  induction rsched with
  | nil =>
    intro q' h
    rw [holesRev_nil] at h
    exact absurd h List.not_mem_nil
  | cons q rest ih =>
    intro q' hmem
    rw [holesRev_cons] at hmem
    rcases List.mem_cons.mp hmem with heq | hrest
    · have h1 : temporalAt L (q :: rest) u = temporalAt L rest q := (Prod.mk.inj heq).1
      by_cases huq : u = q
      · subst huq
        rw [temporalAt_cons_eq] at h1
        exact Nat.ne_of_lt (temporalAt_lt L rest u) h1.symm
      · rw [temporalAt_cons_ne L rest huq] at h1
        exact huq (temporalAt_injective L rest h1)
    · by_cases huq : u = q
      · subst huq
        rw [temporalAt_cons_eq] at hrest
        have hlt := holesRev_lt L rest (L + rest.length, q') hrest
        exact Nat.lt_irrefl (L + rest.length) (lt_trans hlt.1 hlt.2)
      · rw [temporalAt_cons_ne L rest huq] at hrest
        exact ih q' hrest

/-- Characterization of available temporal qubits: a wire `x < L + rsched.length` is available
with respect to `holesRev L rsched` if and only if `x = temporalAt L rsched u` for some logical
qubit `u : Fin L`. -/
theorem isAvailable_iff_mem_temporalAt (L : ℕ) (rsched : List (Fin L)) {x : ℕ}
    (hx : x < L + rsched.length) :
    IsAvailable (holesRev L rsched) x ↔ x ∈ Finset.univ.image (temporalAt L rsched) := by
  constructor
  · revert x
    induction rsched with
    | nil =>
      intro x hx _
      simp only [List.length_nil, add_zero] at hx
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, temporalAt_nil L ⟨x, hx⟩⟩
    | cons q rest ih =>
      intro x hx havail
      by_cases hxb : x = L + rest.length
      · subst hxb
        refine Finset.mem_image.mpr ⟨q, Finset.mem_univ q, ?_⟩
        exact temporalAt_cons_eq L q rest
      · have hx' : x < L + rest.length := by simp only [List.length_cons] at hx; omega
        have havail' : IsAvailable (holesRev L rest) x := fun q' hmem =>
          havail q' (by rw [holesRev_cons]; exact List.mem_cons_of_mem _ hmem)
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (ih hx' havail')
        have huq : u ≠ q := fun heq => by
          subst heq
          exact havail (L + rest.length) (by rw [holesRev_cons]; exact List.mem_cons_self)
        refine Finset.mem_image.mpr ⟨u, Finset.mem_univ u, ?_⟩
        exact temporalAt_cons_ne L rest huq
  · intro hmem
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hmem
    exact temporalAt_isAvailable L rsched u

/-- **Transitive-chain characterization (Section 3, line 666)**: for every logical qubit `u`,
`temporalAt L rsched u` is reached from `u` by a transitive chain of holes in `holesRev L rsched`
(and is maximal by `temporalAt_isAvailable`). -/
theorem temporalAt_chain (L : ℕ) (rsched : List (Fin L)) (u : Fin L) :
    Relation.ReflTransGen (fun a b => (a, b) ∈ holesRev L rsched) u.1
      (temporalAt L rsched u) := by
  induction rsched with
  | nil => rw [temporalAt_nil]
  | cons q rest ih =>
    have hlift : Relation.ReflTransGen (fun a b => (a, b) ∈ holesRev L (q :: rest)) u.1
        (temporalAt L rest u) := by
      have hgen : ∀ y, Relation.ReflTransGen (fun a b => (a, b) ∈ holesRev L rest) u.1 y →
          Relation.ReflTransGen (fun a b => (a, b) ∈ holesRev L (q :: rest)) u.1 y := by
        intro y hy
        induction hy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih' =>
          exact Relation.ReflTransGen.tail ih'
            (by rw [holesRev_cons]; exact List.mem_cons_of_mem _ hstep)
      exact hgen (temporalAt L rest u) ih
    by_cases huq : u = q
    · subst huq
      rw [temporalAt_cons_eq]
      exact Relation.ReflTransGen.tail hlift (by rw [holesRev_cons]; exact List.mem_cons_self)
    · rw [temporalAt_cons_ne L rest huq]
      exact hlift

/-! ### Comb Parity-Matrix Invariant (`IsCombParityMatrix`) -/

/-- Active temporal qubit `t(u)` viewed in `Fin T` for any `T ≥ L + rsched.length`. -/
def temporalAtFinT (L T : ℕ) (rsched : List (Fin L)) (hLT : L + rsched.length ≤ T)
    (u : Fin L) : Fin T :=
  ⟨temporalAt L rsched u, lt_of_lt_of_le (temporalAt_lt L rsched u) hLT⟩

theorem temporalAtFinT_injective (L T : ℕ) (rsched : List (Fin L)) (hLT : L + rsched.length ≤ T) :
    Function.Injective (temporalAtFinT L T rsched hLT) :=
  fun _ _ h => temporalAt_injective L rsched (congrArg Fin.val h)

/-- Layered factorization invariant for the parity matrix of a CNOT comb respecting schedule
`rsched`: `P` factors as `M_h * ... * M_1 * M_0`, where each slice `M_k` is invertible and
supported on the active temporal qubits at stage `k`. -/
def IsCombParityMatrix (L T : ℕ) : (rsched : List (Fin L)) → L + rsched.length ≤ T →
    Matrix (Fin T) (Fin T) (ZMod 2) → Prop
  | [], hLT, P =>
    IsUnit P ∧ SupportedOn (Finset.univ.image (temporalAtFinT L T [] hLT)) P
  | q :: rest, hLT, P =>
    ∃ M_after M_before : Matrix (Fin T) (Fin T) (ZMod 2),
      IsUnit M_after ∧
      SupportedOn (Finset.univ.image (temporalAtFinT L T (q :: rest) hLT)) M_after ∧
      IsCombParityMatrix L T rest (by simp only [List.length_cons] at hLT; omega) M_before ∧
      P = M_after * M_before

theorem IsCombParityMatrix.isUnit {L T : ℕ} :
    ∀ {rsched : List (Fin L)} {hLT : L + rsched.length ≤ T}
      {P : Matrix (Fin T) (Fin T) (ZMod 2)},
      IsCombParityMatrix L T rsched hLT P → IsUnit P
  | [], _, _, h => h.1
  | _ :: _, _, _, ⟨_, _, hMa, _, hMb, rfl⟩ => hMa.mul hMb.isUnit

theorem IsCombParityMatrix.supportedOn_lt {L T : ℕ} :
    ∀ {rsched : List (Fin L)} {hLT : L + rsched.length ≤ T}
      {P : Matrix (Fin T) (Fin T) (ZMod 2)},
      IsCombParityMatrix L T rsched hLT P →
      SupportedOn (Finset.univ.filter fun x : Fin T => x.1 < L + rsched.length) P
  | [], _, _, ⟨_, hsupp⟩ =>
    hsupp.mono fun x hx => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [temporalAtFinT]⟩
  | q :: rest, hLT, _, ⟨_, _, _, hMa, hMb, rfl⟩ => by
    have hsub₁ : Finset.univ.image (temporalAtFinT L T (q :: rest) hLT) ⊆
        Finset.univ.filter (fun x : Fin T => x.1 < L + (q :: rest).length) := by
      intro x hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, temporalAt_lt L (q :: rest) u⟩
    have hsub₂ : Finset.univ.filter (fun x : Fin T => x.1 < L + rest.length) ⊆
        Finset.univ.filter (fun x : Fin T => x.1 < L + (q :: rest).length) := by
      intro x hx
      have hlt := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [List.length_cons]; omega⟩
    exact SupportedOn.mul (hMa.mono hsub₁) (hMb.supportedOn_lt.mono hsub₂)

theorem IsCombParityMatrix.mul_left_supported {L T : ℕ} :
    ∀ {rsched : List (Fin L)} {hLT : L + rsched.length ≤ T}
      {N P : Matrix (Fin T) (Fin T) (ZMod 2)},
      IsUnit N →
      SupportedOn (Finset.univ.image (temporalAtFinT L T rsched hLT)) N →
      IsCombParityMatrix L T rsched hLT P →
      IsCombParityMatrix L T rsched hLT (N * P)
  | [], _, _, _, hNu, hNsupp, ⟨hPu, hPsupp⟩ =>
    ⟨hNu.mul hPu, SupportedOn.mul hNsupp hPsupp⟩
  | _ :: _, _, N, _, hNu, hNsupp, ⟨M_after, M_before, hMa_u, hMa_supp, hMb, rfl⟩ =>
    ⟨N * M_after, M_before, hNu.mul hMa_u, SupportedOn.mul hNsupp hMa_supp, hMb,
      (mul_assoc _ _ _).symm⟩

private theorem toNatCircuit_take_drop {T : ℕ} (C : CnotCircuit T) (k : ℕ) :
    CnotCircuit.toNatCircuit (C.take k) = C.toNatCircuit.take k ∧
      CnotCircuit.toNatCircuit (C.drop k) = C.toNatCircuit.drop k := by
  induction C generalizing k with
  | nil => simp
  | cons g C ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, CnotCircuit.toNatCircuit_cons]
      exact ⟨congrArg _ (ih k).1, (ih k).2⟩

private theorem mem_toNatCircuit_of_mem {T : ℕ} {C : CnotCircuit T} {g : CnotGate T}
    (hg : g ∈ C) :
    GateOp.cnot g.ctrl.1 g.target.1 (fun h => g.ne (Fin.ext h)) ∈ C.toNatCircuit := by
  induction C with
  | nil => exact absurd hg List.not_mem_nil
  | cons g₀ C ih =>
    rw [CnotCircuit.toNatCircuit_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hg)

/-- Every schedule-respecting CNOT circuit on `T ≥ L + rsched.length` qubits has a parity matrix
satisfying `IsCombParityMatrix L T rsched`. -/
theorem IsCombParityMatrix.of_respectsSchedule {L T : ℕ} :
    ∀ (rsched : List (Fin L)) (hLT : L + rsched.length ≤ T) (C : CnotCircuit T),
      RespectsSchedule L rsched C.toNatCircuit →
      IsCombParityMatrix L T rsched hLT C.parityMatrix
  | [], hLT, C, hsched => by
    rw [respectsSchedule_nil_iff] at hsched
    refine ⟨C.isUnit_parityMatrix, SupportedOn.parityMatrix_of_mem fun g hg => ?_⟩
    have hmem := mem_toNatCircuit_of_mem hg
    have hc : g.ctrl.1 < L := hsched _ hmem g.ctrl.1 (by simp)
    have ht : g.target.1 < L := hsched _ hmem g.target.1 (by simp)
    exact ⟨Finset.mem_image.mpr ⟨⟨g.ctrl.1, hc⟩, Finset.mem_univ _,
        Fin.ext (temporalAt_nil L ⟨g.ctrl.1, hc⟩)⟩,
      Finset.mem_image.mpr ⟨⟨g.target.1, ht⟩, Finset.mem_univ _,
        Fin.ext (temporalAt_nil L ⟨g.target.1, ht⟩)⟩⟩
  | q :: rest, hLT, C, hsched => by
    rw [respectsSchedule_cons_iff] at hsched
    obtain ⟨C_pref, C_suf, hEq, hpref, hsuf⟩ := hsched
    let C₁ : CnotCircuit T := C.take C_pref.length
    let C₂ : CnotCircuit T := C.drop C_pref.length
    have hC₁ : C₁.toNatCircuit = C_pref := by
      rw [(toNatCircuit_take_drop C C_pref.length).1, hEq, List.take_left]
    have hC₂ : C₂.toNatCircuit = C_suf := by
      rw [(toNatCircuit_take_drop C C_pref.length).2, hEq, List.drop_left]
    have hsplit : C = C₁ ++ C₂ := (List.take_append_drop C_pref.length C).symm
    have hpar : C.parityMatrix = C₂.parityMatrix * C₁.parityMatrix := by
      conv_lhs => rw [hsplit]
      exact CnotCircuit.parityMatrix_append C₁ C₂
    have hC₂_supp : SupportedOn (Finset.univ.image (temporalAtFinT L T (q :: rest) hLT))
        C₂.parityMatrix := by
      refine SupportedOn.parityMatrix_of_mem fun g hg => ?_
      have hmem : GateOp.cnot g.ctrl.1 g.target.1 (fun h => g.ne (Fin.ext h)) ∈ C_suf :=
        hC₂ ▸ mem_toNatCircuit_of_mem hg
      have hc := hsuf _ hmem (by simp : g.ctrl.1 ∈
        (GateOp.cnot g.ctrl.1 g.target.1 (fun h => g.ne (Fin.ext h))).wiresSet)
      have ht := hsuf _ hmem (by simp : g.target.1 ∈
        (GateOp.cnot g.ctrl.1 g.target.1 (fun h => g.ne (Fin.ext h))).wiresSet)
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hc
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp ht
      exact ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Fin.ext hu⟩,
        Finset.mem_image.mpr ⟨v, Finset.mem_univ _, Fin.ext hv⟩⟩
    exact ⟨C₂.parityMatrix, C₁.parityMatrix, C₂.isUnit_parityMatrix, hC₂_supp,
      of_respectsSchedule rest (by simp only [List.length_cons] at hLT; omega)
        C₁ (hC₁.symm ▸ hpref), hpar⟩

/-- Every comb produced by Algorithm 3 (`combDecomposeCnot`) satisfies `IsCombParityMatrix`. -/
theorem IsCombParityMatrix.of_combDecompose (L : ℕ) (C' : MixedCircuit (Fin L)) :
    let st := combDecompose L C'
    IsCombParityMatrix L (L + st.rsched.length) st.rsched (le_refl _)
      (combDecomposeCnot L C').parityMatrix :=
  of_respectsSchedule _ (le_refl _) (combDecomposeCnot L C')
    (by rw [combDecomposeCnot_toNatCircuit]; exact (combDecompose_invariants L C').2)

/-! ### Phase 2 Slice Reduction (reusing `rowColMatrix`) -/

private theorem isUnit_submatrix_of_supportedOn {L T : ℕ} {t : Fin L → Fin T}
    (ht : Function.Injective t) {P : Matrix (Fin T) (Fin T) (ZMod 2)} (hPu : IsUnit P)
    (hPsupp : SupportedOn (Finset.univ.image t) P) :
    IsUnit (Matrix.of fun i j : Fin L => P (t i) (t j)) := by
  obtain ⟨U, rfl⟩ := hPu
  have hPinv : SupportedOn (Finset.univ.image t) U.inv := SupportedOn.inv hPsupp U.val_inv U.inv_val
  let P_small : Matrix (Fin L) (Fin L) (ZMod 2) := Matrix.of fun i j => U.val (t i) (t j)
  let Q_small : Matrix (Fin L) (Fin L) (ZMod 2) := Matrix.of fun i j => U.inv (t i) (t j)
  refine ⟨⟨P_small, Q_small, ?_, ?_⟩, rfl⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun U.val_inv (t i)) (t j)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [ht.eq_iff] at h1
    rw [← h1]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image t)) (fun r _ hr => by
      have hne : t i ≠ r := fun h => hr (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
      rw [hPsupp.apply (Or.inr hr), ite_eq_right hne, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ h => ht h)]
    rfl
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun U.inv_val (t i)) (t j)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [ht.eq_iff] at h1
    rw [← h1]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image t)) (fun r _ hr => by
      have hne : t i ≠ r := fun h => hr (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
      rw [hPinv.apply (Or.inr hr), ite_eq_right hne, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ h => ht h)]
    rfl

private noncomputable def rowColReduceSlice {L T : ℕ} (G : SimpleGraph (Fin L))
    (hG : G.Connected) (t : Fin L → Fin T) (ht : Function.Injective t)
    (P : Matrix (Fin T) (Fin T) (ZMod 2)) (hPu : IsUnit P)
    (hPsupp : SupportedOn (Finset.univ.image t) P) : CnotCircuit T :=
  let P_small : Matrix (Fin L) (Fin L) (ZMod 2) := Matrix.of fun i j => P (t i) (t j)
  let hP_small_u := isUnit_submatrix_of_supportedOn ht hPu hPsupp
  let opsSmall := (rowColMatrix G hG P_small hP_small_u).reverse
  opsSmall.map fun g => ⟨t g.ctrl, t g.target, fun h => g.ne (ht h)⟩

private theorem map_parityMatrix_apply {L T : ℕ} {t : Fin L → Fin T} (ht : Function.Injective t)
    (ops : CnotCircuit L) :
    let lifted : CnotCircuit T :=
      ops.map fun g => ⟨t g.ctrl, t g.target, fun h => g.ne (ht h)⟩
    SupportedOn (Finset.univ.image t) lifted.parityMatrix ∧
      ∀ i j : Fin L, lifted.parityMatrix (t i) (t j) = ops.parityMatrix i j := by
  induction ops with
  | nil =>
    simp only [List.map_nil, CnotCircuit.parityMatrix_nil]
    refine ⟨SupportedOn.one _, fun i j => ?_⟩
    simp [Matrix.one_apply, ht.eq_iff]
  | cons g ops ih =>
    obtain ⟨hsupp, happ⟩ := ih
    let g' : CnotGate T := ⟨t g.ctrl, t g.target, fun h => g.ne (ht h)⟩
    have hgsupp : SupportedOn (Finset.univ.image t) g'.toRowOp := by
      rw [g'.toRowOp_eq]
      exact SupportedOn.rowOp_mem (Finset.mem_image_of_mem t (Finset.mem_univ g.ctrl))
        (Finset.mem_image_of_mem t (Finset.mem_univ g.target))
    simp only [List.map_cons, CnotCircuit.parityMatrix_cons]
    refine ⟨SupportedOn.mul hsupp hgsupp, fun i j => ?_⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image t)) (fun r _ hr => by
      have hne : t i ≠ r := fun h => hr (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
      rw [hsupp.apply (Or.inr hr), ite_eq_right hne, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ h => ht h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [happ i k]
    congr 1
    have h1 := g'.toRowOp_mul_apply (1 : Matrix (Fin T) (Fin T) (ZMod 2)) (t k) (t j)
    have h2 := g.toRowOp_mul_apply (1 : Matrix (Fin L) (Fin L) (ZMod 2)) k j
    rw [mul_one] at h1 h2
    rw [h1, h2]
    simp only [g', ht.eq_iff, Matrix.one_apply]

private theorem rowColReduceSlice_spec {L T : ℕ} {G : SimpleGraph (Fin L)} (hG : G.Connected)
    {t : Fin L → Fin T} (ht : Function.Injective t)
    (P : Matrix (Fin T) (Fin T) (ZMod 2)) (hPu : IsUnit P)
    (hPsupp : SupportedOn (Finset.univ.image t) P) :
    let ops := rowColReduceSlice G hG t ht P hPu hPsupp
    EdgesInSlice G Finset.univ t ops ∧ ops.parityMatrix * P = 1 := by
  dsimp only [rowColReduceSlice]
  set P_small : Matrix (Fin L) (Fin L) (ZMod 2) := Matrix.of fun i j => P (t i) (t j)
  have hP_small_u := isUnit_submatrix_of_supportedOn ht hPu hPsupp
  set opsSmall : CnotCircuit L := (rowColMatrix G hG P_small hP_small_u).reverse
  have htop : CnotCircuit.RespectsTopology G opsSmall :=
    (rowColMatrix_respectsTopology G hG P_small hP_small_u).reverse
  have hred : CnotCircuit.parityMatrix opsSmall * P_small = 1 := by
    have hpm := rowColMatrix_parityMatrix G hG P_small hP_small_u
    rw [← hpm]
    exact CnotCircuit.parityMatrix_reverse_mul _
  obtain ⟨hsupp, happ⟩ := map_parityMatrix_apply ht opsSmall
  refine ⟨EdgesInSlice.of_forall fun g hg => ?_, ?_⟩
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ⟨g₀.ctrl, Finset.mem_univ _, g₀.target, Finset.mem_univ _, htop.adj hg₀, rfl, rfl⟩
  · ext r s
    by_cases hr : r ∈ Finset.univ.image t
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      by_cases hs : s ∈ Finset.univ.image t
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hs
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [ht.eq_iff]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image t)) (fun k _ hk => by
          have hne : t i ≠ k := fun h => hk (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ i))
          rw [hsupp.apply (Or.inr hk), ite_eq_right hne, zero_mul])]
        rw [Finset.sum_image (fun a _ b _ h => ht h)]
        have h1 := congrFun (congrFun hred i) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        rw [← h1]
        exact Finset.sum_congr rfl fun k _ => by rw [happ i k]; rfl
      · rw [(SupportedOn.mul hsupp hPsupp).apply (Or.inr hs), Matrix.one_apply]
    · rw [(SupportedOn.mul hsupp hPsupp).apply (Or.inl hr), Matrix.one_apply]

/-! ### Single-Step Temporal Qubit Extraction and Extractibility (Section 3, line 693) -/

private theorem connected_induce_univ {L : ℕ} {G : SimpleGraph (Fin L)} (hG : G.Connected) :
    (G.induce ((Finset.univ : Finset (Fin L)) : Set (Fin L))).Connected := by
  let e : G ≃g G.induce ((Finset.univ : Finset (Fin L)) : Set (Fin L)) :=
    { toFun := fun v => ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x; rfl
      map_rel_iff' := by intro _ _; rfl }
  exact hG.map e.toHom e.surjective

private theorem combStep_preconds {L T : ℕ} {q : Fin L} {rest : List (Fin L)}
    {hLT : L + (q :: rest).length ≤ T} {P : Matrix (Fin T) (Fin T) (ZMod 2)}
    (hP : IsCombParityMatrix L T (q :: rest) hLT P) :
    let t := temporalAtFinT L T (q :: rest) hLT
    let e : Fin T := ⟨L + rest.length, by simp only [List.length_cons] at hLT; omega⟩
    (∃ u ∈ (Finset.univ : Finset (Fin L)), P (t u) e = 1) ∧
      (∃ c : Fin L → ZMod 2, ∀ j : Fin T,
        ∑ u ∈ Finset.univ, c u * P (t u) j = if e = j then 1 else 0) := by
  intro t e
  obtain ⟨M_after, M_before, hMa_u, hMa_supp, hMb, rfl⟩ := hP
  have hMb_supp := hMb.supportedOn_lt
  have he_not : e ∉ Finset.univ.filter (fun x : Fin T => x.1 < L + rest.length) := by
    simp [e]
  have hte : t q = e := Fin.ext (temporalAt_cons_eq L q rest)
  have he_mem : e ∈ Finset.univ.image t := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hte⟩
  have hMb_col : ∀ k : Fin T, M_before k e = if k = e then 1 else 0 := fun k =>
    hMb_supp.apply (Or.inr he_not)
  have hMb_row : ∀ j : Fin T, M_before e j = if e = j then 1 else 0 := fun j =>
    hMb_supp.apply (Or.inl he_not)
  have hP_col : ∀ i : Fin T, (M_after * M_before) i e = M_after i e := fun i => by
    rw [Matrix.mul_apply]
    have hterm : ∀ k, M_after i k * M_before k e = if k = e then M_after i k else 0 := fun k => by
      rw [hMb_col k]; split_ifs <;> simp
    simp [hterm]
  obtain ⟨U, hU⟩ := hMa_u
  have hUinv_supp : SupportedOn (Finset.univ.image t) U.inv :=
    SupportedOn.inv (hU ▸ hMa_supp) U.val_inv U.inv_val
  constructor
  · by_contra hnone
    push Not at hnone
    have hzero : ∀ i : Fin T, M_after i e = 0 := by
      intro i
      by_cases hi : i ∈ Finset.univ.image t
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hi
        by_contra hne
        have h1 := hnone u (Finset.mem_univ u)
        rw [hP_col (t u)] at h1
        exact h1 (zmod2_eq_one_of_ne_zero hne)
      · rw [hMa_supp.apply (Or.inl hi), ite_eq_right (fun (h : i = e) => hi (h ▸ he_mem))]
    have h1 := congrFun (congrFun U.inv_val e) e
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : ∑ k, U.inv e k * U.val k e = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hU, hzero k, mul_zero]
    rw [h0] at h1
    exact absurd h1 (by decide)
  · refine ⟨fun u => U.inv e (t u), fun j => ?_⟩
    have hmul : (U.inv * (M_after * M_before)) e j = M_before e j := by
      rw [← mul_assoc, ← hU, U.inv_val, one_mul]
    rw [hMb_row j] at hmul
    rw [← hmul, Matrix.mul_apply]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image t)) (fun k _ hk => by
      have hne : e ≠ k := fun h => hk (h ▸ he_mem)
      rw [hUinv_supp.apply (Or.inr hk), ite_eq_right hne, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ h => temporalAtFinT_injective L T (q :: rest) hLT h)]

/-- **Single elimination step of Algorithm 4 (`alg:combsynth`)**: eliminates the latest temporal
qubit `e = L + rest.length` using `rowColElim` on the active slice `temporalAtFinT L T (q :: rest)`
along `G`. -/
private noncomputable def combSynthStep {L T : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (q : Fin L) (rest : List (Fin L)) (hLT : L + (q :: rest).length ≤ T)
    (P : Matrix (Fin T) (Fin T) (ZMod 2))
    (hP : IsCombParityMatrix L T (q :: rest) hLT P) : CnotCircuit T :=
  let t := temporalAtFinT L T (q :: rest) hLT
  let e : Fin T := ⟨L + rest.length, by simp only [List.length_cons] at hLT; omega⟩
  have hpre := combStep_preconds hP
  rowColElim G Finset.univ (connected_induce_univ hG) (Finset.mem_univ q) t
    (temporalAtFinT_injective L T (q :: rest) hLT) e P hpre.1 hpre.2

private theorem combSynthStep_spec {L T : ℕ} {G : SimpleGraph (Fin L)} (hG : G.Connected)
    (q : Fin L) (rest : List (Fin L)) (hLT : L + (q :: rest).length ≤ T)
    (P : Matrix (Fin T) (Fin T) (ZMod 2))
    (hP : IsCombParityMatrix L T (q :: rest) hLT P) :
    let t := temporalAtFinT L T (q :: rest) hLT
    let e : Fin T := ⟨L + rest.length, by simp only [List.length_cons] at hLT; omega⟩
    let ops := combSynthStep G hG q rest hLT P hP
    EdgesInSlice G Finset.univ t ops ∧
      (∀ j : Fin T, (ops.parityMatrix * P) e j = if e = j then 1 else 0) ∧
      (∀ i : Fin T, (ops.parityMatrix * P) i e = if i = e then 1 else 0) ∧
      IsCombParityMatrix L T rest (by simp only [List.length_cons] at hLT; omega)
        (ops.parityMatrix * P) := by
  intro t e ops
  have hpre := combStep_preconds hP
  have hspec := rowColElim_spec (connected_induce_univ hG) (Finset.mem_univ q)
    (temporalAtFinT_injective L T (q :: rest) hLT) e P hpre.1 hpre.2
  have hte : t q = e := Fin.ext (temporalAt_cons_eq L q rest)
  have he_mem : e ∈ Finset.univ.image t := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hte⟩
  obtain ⟨M_after, M_before, hMa_u, hMa_supp, hMb, hPeq⟩ := hP
  have hMb_supp := hMb.supportedOn_lt
  have he_not : e ∉ Finset.univ.filter (fun x : Fin T => x.1 < L + rest.length) := by simp [e]
  have hrow : ∀ j : Fin T, (ops.parityMatrix * P) e j = if e = j then 1 else 0 := by
    intro j
    have h1 := hspec.2.1 j
    dsimp only [t] at hte
    rw [hte] at h1
    exact h1
  have hcol : ∀ i : Fin T, (ops.parityMatrix * P) i e = if i = e then 1 else 0 := by
    intro i
    by_cases hi : i ∈ Finset.univ.image t
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hi
      by_cases huq : u = q
      · subst huq; rw [hte, ite_eq_left rfl]; simpa [hte] using hrow e
      · have hne : t u ≠ e := fun h =>
          huq (temporalAtFinT_injective L T (q :: rest) hLT (h.trans hte.symm))
        rw [ite_eq_right hne]
        exact hspec.2.2.1 u (Finset.mem_univ u) huq
    · have hne : i ≠ e := fun h => hi (h ▸ he_mem)
      rw [ite_eq_right hne, hPeq, ← mul_assoc]
      have hNsupp : SupportedOn (Finset.univ.image t) (ops.parityMatrix * M_after) :=
        SupportedOn.mul hspec.1.supportedOn hMa_supp
      rw [SupportedOn.mul_apply_of_notMem hNsupp hi e, hMb_supp.apply (Or.inr he_not),
        ite_eq_right hne]
  refine ⟨hspec.1, hrow, hcol, ?_⟩
  have hN_unit : IsUnit (ops.parityMatrix * M_after) := ops.isUnit_parityMatrix.mul hMa_u
  have hN_supp_t : SupportedOn (Finset.univ.image t) (ops.parityMatrix * M_after) :=
    SupportedOn.mul hspec.1.supportedOn hMa_supp
  obtain ⟨U_b, hUb⟩ := hMb.isUnit
  have hUb_inv_supp : SupportedOn (Finset.univ.filter fun x : Fin T => x.1 < L + rest.length)
      U_b.inv := SupportedOn.inv (hUb ▸ hMb_supp) U_b.val_inv U_b.inv_val
  have hN_eq : ops.parityMatrix * M_after = (ops.parityMatrix * P) * U_b.inv := by
    rw [hPeq, ← mul_assoc, mul_assoc (ops.parityMatrix * M_after), ← hUb, U_b.val_inv, mul_one]
  have hN_row : ∀ j : Fin T, (ops.parityMatrix * M_after) e j = if e = j then 1 else 0 := by
    intro j
    rw [hN_eq, Matrix.mul_apply]
    have hterm : ∀ k, (ops.parityMatrix * P) e k * U_b.inv k j =
        if e = k then U_b.inv k j else 0 := fun k => by
      rw [hrow k]; split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hUb_inv_supp.apply (Or.inl he_not)
  have hN_col : ∀ i : Fin T, (ops.parityMatrix * M_after) i e = if i = e then 1 else 0 := by
    intro i
    rw [hN_eq, Matrix.mul_apply]
    have hterm : ∀ k, (ops.parityMatrix * P) i k * U_b.inv k e =
        if k = e then (ops.parityMatrix * P) i k else 0 := fun k => by
      rw [hUb_inv_supp.apply (Or.inr he_not)]; split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hcol i
  have hN_erase : SupportedOn ((Finset.univ.image t).erase e) (ops.parityMatrix * M_after) :=
    SupportedOn.erase_of_unitRowCol hN_supp_t hN_row hN_col
  have hsub : (Finset.univ.image t).erase e ⊆ Finset.univ.image
      (temporalAtFinT L T rest (by simp only [List.length_cons] at hLT; omega)) := by
    intro x hx
    obtain ⟨hxe, hximg⟩ := Finset.mem_erase.mp hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hximg
    have huq : u ≠ q := fun h => hxe (h ▸ hte)
    refine Finset.mem_image.mpr ⟨u, Finset.mem_univ u, Fin.ext ?_⟩
    exact (temporalAt_cons_ne L rest huq).symm
  have hN_rest : SupportedOn
      (Finset.univ.image (temporalAtFinT L T rest (by simp only [List.length_cons] at hLT; omega)))
      (ops.parityMatrix * M_after) := hN_erase.mono hsub
  rw [hPeq, ← mul_assoc]
  exact IsCombParityMatrix.mul_left_supported hN_unit hN_rest hMb

private theorem isExtractible_of_isCombParityMatrix {L : ℕ}
    (q : Fin L) (rest : List (Fin L)) (P : Matrix (Fin (L + (q :: rest).length))
      (Fin (L + (q :: rest).length)) (ZMod 2))
    (hP : IsCombParityMatrix L (L + (q :: rest).length) (q :: rest) (le_refl _) P) :
    IsExtractible (holesRev L (q :: rest)) P ⟨L + rest.length, by simp⟩ := by
  have : Nonempty (Fin L) := ⟨q⟩
  have hG : (⊤ : SimpleGraph (Fin L)).Connected := SimpleGraph.connected_top
  have hspec := combSynthStep_spec hG q rest (le_refl _) P hP
  refine ⟨?_, combSynthStep ⊤ hG q rest (le_refl _) P hP, ?_, hspec.2.1, hspec.2.2.1⟩
  · change IsAvailable (holesRev L (q :: rest)) (L + rest.length)
    rw [← temporalAt_cons_eq L q rest]
    exact temporalAt_isAvailable L (q :: rest) q
  · intro g hg
    obtain ⟨u, -, v, -, -, hcu, htv⟩ := hspec.1.mem hg
    refine ⟨?_, ?_⟩
    · rw [hcu]; exact temporalAt_isAvailable L (q :: rest) u
    · rw [htv]; exact temporalAt_isAvailable L (q :: rest) v

/-- **Existence of an extractible temporal qubit (Section 3, line 693)**: whenever Algorithm 3
cuts out at least one single-qubit gate (`st.rsched = q :: rest`), the latest temporal qubit
`e = L + rest.length` is extractible using operations exclusively on available temporal qubits. -/
theorem exists_extractible_of_combDecompose {L : ℕ} (C' : MixedCircuit (Fin L))
    {q : Fin L} {rest : List (Fin L)} (hr : (combDecompose L C').rsched = q :: rest) :
    let st := combDecompose L C'
    let e : Fin (L + st.rsched.length) := ⟨L + rest.length, by rw [hr]; simp⟩
    IsExtractible (holesRev L st.rsched) (combDecomposeCnot L C').parityMatrix e := by
  have haux : ∀ (r : List (Fin L)) (P : Matrix (Fin (L + r.length)) (Fin (L + r.length)) (ZMod 2)),
      IsCombParityMatrix L (L + r.length) r (le_refl _) P →
      ∀ (hr : r = q :: rest),
        IsExtractible (holesRev L r) P ⟨L + rest.length, by rw [hr]; simp⟩ := by
    intro r P hP hr
    subst hr
    exact isExtractible_of_isCombParityMatrix q rest P hP
  exact haux (combDecompose L C').rsched (combDecomposeCnot L C').parityMatrix
    (IsCombParityMatrix.of_combDecompose L C') hr

/-! ### Algorithm 4 (`alg:combsynth`): CombSynth and Complete Soundness -/

/-- Recursive reduction phase of Algorithm 4 (`alg:combsynth`): eliminates all temporal qubits in
reverse hole order via `combSynthStep`, then reduces the final logical slice via
`rowColReduceSlice`. -/
private noncomputable def combSynthReduce {L T : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected) :
    (rsched : List (Fin L)) → (hLT : L + rsched.length ≤ T) →
      (P : Matrix (Fin T) (Fin T) (ZMod 2)) → IsCombParityMatrix L T rsched hLT P →
      CnotCircuit T
  | [], hLT, P, hP =>
    rowColReduceSlice G hG (temporalAtFinT L T [] hLT)
      (temporalAtFinT_injective L T [] hLT) P hP.1 hP.2
  | q :: rest, hLT, P, hP =>
    let opsStep := combSynthStep G hG q rest hLT P hP
    let hspec := combSynthStep_spec hG q rest hLT P hP
    opsStep ++ combSynthReduce G hG rest (by simp only [List.length_cons] at hLT; omega)
      (opsStep.parityMatrix * P) hspec.2.2.2

private theorem edgesInSlice_toNat_slice {L T : ℕ} {G : SimpleGraph (Fin L)}
    {rsched : List (Fin L)} {hLT : L + rsched.length ≤ T} {ops : CnotCircuit T}
    (hslice : EdgesInSlice G Finset.univ (temporalAtFinT L T rsched hLT) ops) :
    (∀ g ∈ ops.toNatCircuit, g.wiresSet ⊆ Finset.univ.image (temporalAt L rsched)) ∧
      RespectsLogicalTopology G rsched ops.toNatCircuit := by
  induction ops with
  | nil =>
    rw [CnotCircuit.toNatCircuit_nil, respectsLogicalTopology_iff]
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons g ops ih =>
    obtain ⟨h1, h2⟩ := ih (EdgesInSlice.of_forall fun x hx =>
      hslice.mem (List.mem_cons_of_mem _ hx))
    obtain ⟨u, -, v, -, hadj, hcu, htv⟩ := hslice.mem List.mem_cons_self
    rw [CnotCircuit.toNatCircuit_cons, respectsLogicalTopology_iff]
    rw [respectsLogicalTopology_iff] at h2
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · intro y hy
        simp only [GateOp.wiresSet_cnot, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · rw [congrArg Fin.val hcu]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
        · rw [congrArg Fin.val htv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
      · exact h1 x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · intro hc ht
        have huc : (⟨g.ctrl.1, hc⟩ : Fin (L + rsched.length)) = temporalAtFin L rsched u :=
          Fin.ext (by simpa [temporalAtFinT] using congrArg Fin.val hcu)
        have hvt : (⟨g.target.1, ht⟩ : Fin (L + rsched.length)) = temporalAtFin L rsched v :=
          Fin.ext (by simpa [temporalAtFinT] using congrArg Fin.val htv)
        rw [huc, hvt, logicalOfFin_temporalAtFin, logicalOfFin_temporalAtFin]
        exact hadj
      · exact h2 x hx

private theorem respectsLogicalTopology_cons_of_rest {L : ℕ} {G : SimpleGraph (Fin L)}
    {q : Fin L} {rest : List (Fin L)} {C : MixedCircuit ℕ}
    (hsched : RespectsSchedule L rest C) (htop : RespectsLogicalTopology G rest C) :
    RespectsLogicalTopology G (q :: rest) C := by
  rw [respectsLogicalTopology_iff] at htop ⊢
  intro g hg
  have h0 := htop g hg
  cases g with
  | single _ _ => trivial
  | cnot c t hne =>
    intro hc ht
    have hc' : c < L + rest.length := hsched.wires_lt _ hg c (by simp)
    have ht' : t < L + rest.length := hsched.wires_lt _ hg t (by simp)
    have h1 := h0 hc' ht'
    rwa [logicalOfFin_castLE L q rest ⟨c, hc'⟩, logicalOfFin_castLE L q rest ⟨t, ht'⟩]

private theorem combSynthReduce_spec {L T : ℕ} {G : SimpleGraph (Fin L)} (hG : G.Connected) :
    ∀ (rsched : List (Fin L)) (hLT : L + rsched.length ≤ T)
      (P : Matrix (Fin T) (Fin T) (ZMod 2)) (hP : IsCombParityMatrix L T rsched hLT P),
      let ops := combSynthReduce G hG rsched hLT P hP
      ops.parityMatrix * P = 1 ∧
        RespectsSchedule L rsched (CnotCircuit.toNatCircuit ops.reverse) ∧
        RespectsLogicalTopology G rsched (CnotCircuit.toNatCircuit ops.reverse) := by
  intro rsched
  induction rsched with
  | nil =>
    intro hLT P hP
    dsimp only [combSynthReduce]
    set ops := rowColReduceSlice G hG (temporalAtFinT L T [] hLT)
      (temporalAtFinT_injective L T [] hLT) P hP.1 hP.2
    have hspec := rowColReduceSlice_spec hG (temporalAtFinT_injective L T [] hLT) P hP.1 hP.2
    obtain ⟨hwires, htop⟩ := edgesInSlice_toNat_slice hspec.1.reverse
    refine ⟨hspec.2, ?_, htop⟩
    rw [respectsSchedule_nil_iff]
    intro g hg x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hwires g hg hx)
    rw [temporalAt_nil]
    exact u.2
  | cons q rest ih =>
    intro hLT P hP
    dsimp only [combSynthReduce]
    set opsStep := combSynthStep G hG q rest hLT P hP
    have hstep := combSynthStep_spec hG q rest hLT P hP
    set opsRest := combSynthReduce G hG rest (by simp only [List.length_cons] at hLT; omega)
      (opsStep.parityMatrix * P) hstep.2.2.2
    obtain ⟨hmul_rest, hsched_rest, htop_rest⟩ :=
      ih (by simp only [List.length_cons] at hLT; omega) (opsStep.parityMatrix * P) hstep.2.2.2
    obtain ⟨hwires_step, htop_step⟩ := edgesInSlice_toNat_slice hstep.1.reverse
    have hrev_eq : CnotCircuit.toNatCircuit (opsStep ++ opsRest).reverse =
        CnotCircuit.toNatCircuit opsRest.reverse ++ CnotCircuit.toNatCircuit opsStep.reverse := by
      rw [List.reverse_append, CnotCircuit.toNatCircuit_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [CnotCircuit.parityMatrix_append, mul_assoc]
      exact hmul_rest
    · rw [hrev_eq, respectsSchedule_cons_iff]
      exact ⟨CnotCircuit.toNatCircuit opsRest.reverse, CnotCircuit.toNatCircuit opsStep.reverse,
        rfl, hsched_rest, hwires_step⟩
    · rw [hrev_eq, respectsLogicalTopology_iff]
      rw [respectsLogicalTopology_iff] at htop_step
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact respectsLogicalTopology_iff.mp
          (respectsLogicalTopology_cons_of_rest hsched_rest htop_rest) g h1
      · exact htop_step g h2

/-- **Algorithm 4 (`alg:combsynth`, CombSynth)**: given a connected topology `G` on `L` logical
qubits and a schedule-respecting CNOT comb `C` on `L + rsched.length` temporal qubits, synthesizes
a new CNOT comb on the same temporal qubits and holes `holesRev L rsched` with the exact same
parity matrix that respects `G` under every plugging map `p`. -/
noncomputable def combSynth {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (rsched : List (Fin L)) (C : CnotCircuit (L + rsched.length))
    (hsched : RespectsSchedule L rsched C.toNatCircuit) :
    CnotCircuit (L + rsched.length) :=
  (combSynthReduce G hG rsched (le_refl _) C.parityMatrix
    (IsCombParityMatrix.of_respectsSchedule rsched (le_refl _) C hsched)).reverse

/-- **Parity-matrix soundness of Algorithm 4 (`combSynth`)**: the synthesized comb has the exact
same parity matrix as the input comb `C`. -/
theorem combSynth_parityMatrix {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (rsched : List (Fin L)) (C : CnotCircuit (L + rsched.length))
    (hsched : RespectsSchedule L rsched C.toNatCircuit) :
    (combSynth G hG rsched C hsched).parityMatrix = C.parityMatrix := by
  unfold combSynth
  exact CnotCircuit.parityMatrix_reverse_of_mul_eq_one _
    (combSynthReduce_spec hG rsched (le_refl _) C.parityMatrix _).1

/-- The comb produced by Algorithm 4 respects the causal hole schedule `rsched`. -/
theorem combSynth_respectsSchedule {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (rsched : List (Fin L)) (C : CnotCircuit (L + rsched.length))
    (hsched : RespectsSchedule L rsched C.toNatCircuit) :
    RespectsSchedule L rsched (combSynth G hG rsched C hsched).toNatCircuit :=
  (combSynthReduce_spec hG rsched (le_refl _) C.parityMatrix _).2.1

/-- **Comb validity of Algorithm 4 (`combSynth`)**: the output of Algorithm 4 is a valid comb
(Definition 2.1, `IsComb`). -/
theorem combSynth_isComb {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (rsched : List (Fin L)) (C : CnotCircuit (L + rsched.length))
    (hsched : RespectsSchedule L rsched C.toNatCircuit) :
    IsComb (combSynth G hG rsched C hsched).toNatCircuit (holesRev L rsched) :=
  (combSynth_respectsSchedule G hG rsched C hsched).isComb

/-- Every CNOT gate emitted by Algorithm 4 connects adjacent logical qubits of `G`. -/
theorem combSynth_respectsLogicalTopology {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (rsched : List (Fin L)) (C : CnotCircuit (L + rsched.length))
    (hsched : RespectsSchedule L rsched C.toNatCircuit) :
    RespectsLogicalTopology G rsched (combSynth G hG rsched C hsched).toNatCircuit :=
  (combSynthReduce_spec hG rsched (le_refl _) C.parityMatrix _).2.2

/-- **Universal plugging soundness of Algorithm 4 (`alg:combsynth`)**: for *every* plugging map
`p : (ℕ × ℕ) → Gate 1`, composing `combSynth G hG rsched C hsched` with `p` via Algorithm 2
succeeds, yields a circuit respecting topology `G`, and implements the exact same `L`-qubit
quantum unitary as composing `C` with `p`. -/
theorem combSynth_plugged_correct {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (rsched : List (Fin L)) (C : CnotCircuit (L + rsched.length))
    (hsched : RespectsSchedule L rsched C.toNatCircuit)
    (p : (ℕ × ℕ) → Gate 1) :
    let C' := combSynth G hG rsched C hsched
    ∃ (out out' : MixedCircuit ℕ)
      (hlt : ∀ g ∈ out, ∀ x ∈ g.wiresSet, x < L)
      (hlt' : ∀ g ∈ out', ∀ x ∈ g.wiresSet, x < L),
      combCompose C.toNatCircuit (holesRev L rsched) p = some out ∧
      combCompose C'.toNatCircuit (holesRev L rsched) p = some out' ∧
      (out'.toFin hlt').RespectsTopology G ∧
      (out'.toFin hlt').toQuantumCircuit.matrix = (out.toFin hlt).toQuantumCircuit.matrix := by
  intro C'
  have hsched' := combSynth_respectsSchedule G hG rsched C hsched
  have htop' := combSynth_respectsLogicalTopology G hG rsched C hsched
  have hpar := combSynth_parityMatrix G hG rsched C hsched
  obtain ⟨out, out', hlt, hlt', hcomp, hcomp', hmat⟩ :=
    combCompose_matrix_eq_of_parityMatrix_eq rsched C C' hsched hsched' hpar.symm p
  obtain ⟨out₂, hcomp₂, -, htop₂, -⟩ := combCompose_of_respectsSchedule (N := L + rsched.length)
    (G := G) rsched (le_refl _) C'.toNatCircuit hsched' htop' p
  have houtEq : out₂ = out' := Option.some.inj (hcomp₂.symm.trans hcomp')
  subst houtEq
  exact ⟨out, out₂, hlt, hlt', hcomp, hcomp', htop₂ hlt', hmat.symm⟩

/-! ### End-to-End Routing of General Mixed Circuits (Section 3, lines 638 & 711) -/

private theorem routeCircuit_exists {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (C : MixedCircuit (Fin L)) :
    ∃ C_routed : MixedCircuit (Fin L),
      C_routed.RespectsTopology G ∧
      C_routed.toQuantumCircuit.matrix = C.toQuantumCircuit.matrix := by
  set st := combDecompose L C
  set C_comb := combDecomposeCnot L C
  have hsched : RespectsSchedule L st.rsched C_comb.toNatCircuit := by
    rw [combDecomposeCnot_toNatCircuit]
    exact (combDecompose_invariants L C).2
  obtain ⟨out, out', hlt, hlt', hcomp, -, htop', hmat'⟩ :=
    combSynth_plugged_correct G hG st.rsched C_comb hsched st.plugMap
  obtain ⟨out₀, hlt₀, hcomp₀, hmat₀⟩ := combDecompose_roundtrip_matrix L C
  dsimp only [C_comb] at hcomp
  rw [combDecomposeCnot_toNatCircuit] at hcomp
  have houtEq : out = out₀ := Option.some.inj (hcomp.symm.trans hcomp₀)
  subst houtEq
  refine ⟨out'.toFin hlt', htop', ?_⟩
  rw [hmat']
  exact hmat₀

/-- **End-to-end CombSynth circuit routing pipeline (Section 3, lines 638 & 711)**:
decomposes `C` into a CNOT comb via Algorithm 3 (`combDecompose`), resynthesizes the comb onto
topology `G` via Algorithm 4 (`combSynth`), and plugs all single-qubit gates back in via
Algorithm 2 (`combCompose`). -/
noncomputable def routeCircuit {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (C : MixedCircuit (Fin L)) : MixedCircuit (Fin L) :=
  (routeCircuit_exists G hG C).choose

/-- **Topology soundness of end-to-end CombSynth routing**: every CNOT gate in `routeCircuit G hG C`
acts along an edge of `G`. -/
theorem routeCircuit_respectsTopology {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (C : MixedCircuit (Fin L)) : (routeCircuit G hG C).RespectsTopology G :=
  (routeCircuit_exists G hG C).choose_spec.1

/-- **Unitary soundness of end-to-end CombSynth routing**: `routeCircuit G hG C` implements the
exact same unitary matrix on `Cslib.Quantum.Qubits L` as `C`. -/
theorem routeCircuit_matrix {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (C : MixedCircuit (Fin L)) :
    (routeCircuit G hG C).toQuantumCircuit.matrix = C.toQuantumCircuit.matrix :=
  (routeCircuit_exists G hG C).choose_spec.2

/-- **State-vector soundness of end-to-end CombSynth routing**: `routeCircuit G hG C` induces the
exact same linear isometry on `Cslib.Quantum.Qubits L` as `C`. -/
theorem routeCircuit_eval {L : ℕ} (G : SimpleGraph (Fin L)) (hG : G.Connected)
    (C : MixedCircuit (Fin L)) (ψ : Qubits L) :
    (routeCircuit G hG C).toQuantumCircuit.eval ψ = C.toQuantumCircuit.eval ψ := by
  simp only [Circuit.eval, routeCircuit_matrix]

/-! ### Worked Example from Figures 6–7 (`fig:submatrixgen`, `fig:submatrixrowop`) -/

/-- The `8 × 8` parity matrix from Figure 6 (`fig:submatrixgen`, lines 719–727). -/
def fig6_parityMatrix : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![0, 0, 0, 1, 1, 0, 1, 1;
     0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0, 0, 0;
     1, 1, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     1, 1, 0, 1, 0, 0, 1, 0;
     1, 1, 0, 1, 1, 0, 1, 1]

/-- Hole schedule `[2, 2, 1, 1]` corresponding to holes `{(1,4), (4,5), (2,6), (6,7)}`
(Section 2.3, line 562 & Figure 6). -/
def fig6_rsched : List (Fin 4) := [2, 2, 1, 1]

/-- Verification of Figure 6 (`fig:submatrixgen`, lines 730–736): the initial `4 × 8` active-row
submatrix extracts rows `(0, 5, 7, 3)` in logical-qubit order. -/
theorem fig6_submatrix :
    subMatrix (temporalAtFinT 4 8 fig6_rsched (by simp [fig6_rsched])) fig6_parityMatrix =
      !![0, 0, 0, 1, 1, 0, 1, 1;
         0, 0, 0, 0, 0, 1, 0, 0;
         1, 1, 0, 1, 1, 0, 1, 1;
         1, 1, 0, 1, 0, 0, 0, 0] := by
  have ht0 : temporalAtFinT 4 8 fig6_rsched (by simp [fig6_rsched]) 0 = 0 := Fin.ext (by
    simp [temporalAtFinT, fig6_rsched, temporalAt_cons_ne, temporalAt_nil])
  have ht1 : temporalAtFinT 4 8 fig6_rsched (by simp [fig6_rsched]) 1 = 5 := Fin.ext (by
    simp [temporalAtFinT, fig6_rsched, temporalAt_cons_ne, temporalAt_cons_eq])
  have ht2 : temporalAtFinT 4 8 fig6_rsched (by simp [fig6_rsched]) 2 = 7 := Fin.ext (by
    simp [temporalAtFinT, fig6_rsched, temporalAt_cons_eq])
  have ht3 : temporalAtFinT 4 8 fig6_rsched (by simp [fig6_rsched]) 3 = 3 := Fin.ext (by
    simp [temporalAtFinT, fig6_rsched, temporalAt_cons_ne, temporalAt_nil])
  ext i j
  rw [subMatrix_apply]
  match i with
  | 0 => rw [ht0]; fin_cases j <;> decide
  | 1 => rw [ht1]; fin_cases j <;> decide
  | 2 => rw [ht2]; fin_cases j <;> decide
  | 3 => rw [ht3]; fin_cases j <;> decide

/-- The 12 row operations from Figure 7 (`fig:submatrixrowop`, lines 785–795):
`R(7,0), R(3,7), R(4,7), R(0,7), R(6,4), R(3,6), R(3,4), R(0,3), R(0,4), R(0,2), R(1,0), R(1,2)`. -/
def fig7_ops : CnotCircuit 8 :=
  [⟨7, 0, by decide⟩, ⟨3, 7, by decide⟩, ⟨4, 7, by decide⟩, ⟨0, 7, by decide⟩,
   ⟨6, 4, by decide⟩, ⟨3, 6, by decide⟩, ⟨3, 4, by decide⟩, ⟨0, 3, by decide⟩,
   ⟨0, 4, by decide⟩, ⟨0, 2, by decide⟩, ⟨1, 0, by decide⟩, ⟨1, 2, by decide⟩]

/-- Verification of Figure 7 (`fig:submatrixrowop`): applying the 12 row operations `fig7_ops`
reduces `fig6_parityMatrix` to the identity matrix `1`, so `fig7_ops.reverse` synthesizes
`fig6_parityMatrix`. -/
theorem fig7_combSynth_reduction :
    fig7_ops.parityMatrix * fig6_parityMatrix = 1 ∧
      CnotCircuit.parityMatrix fig7_ops.reverse = fig6_parityMatrix := by
  have hred : fig7_ops.parityMatrix * fig6_parityMatrix = 1 := by
    rw [← CnotCircuit.foldl_rowOp_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fig7_ops, fig6_parityMatrix, CnotGate.toRowOp_mul_apply, zmod2_add_self]
  exact ⟨hred, CnotCircuit.parityMatrix_reverse_of_mul_eq_one fig7_ops hred⟩

/-- The synthesized 12-gate CNOT circuit `fig7_ops.reverse` from Figure 7 forms a valid comb
(Definition 2.1, `IsComb`) with holes `[(4, 5), (6, 7), (2, 6), (1, 4)]` (eliminating temporal
qubits in order `5, 7, 6, 4`). -/
theorem fig7_isComb :
    IsComb (CnotCircuit.toNatCircuit fig7_ops.reverse) [(4, 5), (6, 7), (2, 6), (1, 4)] := by
  rw [isComb_iff]
  intro p
  have h1 : plugOneHole (CnotCircuit.toNatCircuit fig7_ops.reverse) 4 5 (p (4, 5))
      [((6, 7), p (6, 7)), ((2, 6), p (2, 6)), ((1, 4), p (1, 4))] =
      some (CnotCircuit.toNatCircuit fig7_ops.reverse ++ [GateOp.single 4 (p (4, 5))],
        [((6, 7), p (6, 7)), ((2, 6), p (2, 6)), ((1, 4), p (1, 4))]) := by
    refine (plugOneHole_eq_some (by decide) ?_ ?_).trans ?_
    · simp [fig7_ops, splitCausalAfter_eq, splitCausalGo_cons, splitCausalGo_nil,
        CnotCircuit.toNatCircuit_cons, CnotCircuit.toNatCircuit_nil]
    · simp [GateOp.renameNat_of_ne]
    · simp [fig7_ops, splitCausalAfter_eq, splitCausalGo_cons, splitCausalGo_nil,
        CnotCircuit.toNatCircuit_cons, CnotCircuit.toNatCircuit_nil, GateOp.renameNat_of_ne]
  rw [combCompose_cons]
  simp only [List.map_cons, List.map_nil]
  rw [h1]
  dsimp only
  rw [combComposeLoop_cons]
  have h2 : plugOneHole
      (CnotCircuit.toNatCircuit fig7_ops.reverse ++ [GateOp.single 4 (p (4, 5))]) 6 7 (p (6, 7))
      [((2, 6), p (2, 6)), ((1, 4), p (1, 4))] =
      some (
        [GateOp.cnot 1 2 (by decide), GateOp.cnot 1 0 (by decide), GateOp.cnot 0 2 (by decide),
         GateOp.cnot 0 4 (by decide), GateOp.cnot 0 3 (by decide), GateOp.cnot 3 4 (by decide),
         GateOp.cnot 3 6 (by decide), GateOp.cnot 6 4 (by decide),
         GateOp.single 6 (p (6, 7)),
         GateOp.cnot 0 6 (by decide), GateOp.cnot 4 6 (by decide), GateOp.cnot 3 6 (by decide),
         GateOp.cnot 6 0 (by decide), GateOp.single 4 (p (4, 5))],
        [((2, 6), p (2, 6)), ((1, 4), p (1, 4))]) := by
    refine (plugOneHole_eq_some (by decide) ?_ ?_).trans ?_
    · simp [fig7_ops, splitCausalAfter_eq, splitCausalGo_cons, splitCausalGo_nil,
        CnotCircuit.toNatCircuit_cons, CnotCircuit.toNatCircuit_nil]
    · simp [GateOp.renameNat_of_ne]
    · simp [fig7_ops, splitCausalAfter_eq, splitCausalGo_cons, splitCausalGo_nil,
        CnotCircuit.toNatCircuit_cons, CnotCircuit.toNatCircuit_nil, GateOp.renameNat_of_ne,
        GateOp.renameNat_self, GateOp.renameQubit_cnot, GateOp.renameQubit_single]
  rw [h2]
  dsimp only
  rw [combComposeLoop_cons]
  have h3 : plugOneHole
      [GateOp.cnot 1 2 (by decide), GateOp.cnot 1 0 (by decide), GateOp.cnot 0 2 (by decide),
       GateOp.cnot 0 4 (by decide), GateOp.cnot 0 3 (by decide), GateOp.cnot 3 4 (by decide),
       GateOp.cnot 3 6 (by decide), GateOp.cnot 6 4 (by decide),
       GateOp.single 6 (p (6, 7)),
       GateOp.cnot 0 6 (by decide), GateOp.cnot 4 6 (by decide), GateOp.cnot 3 6 (by decide),
       GateOp.cnot 6 0 (by decide), GateOp.single 4 (p (4, 5))]
      2 6 (p (2, 6)) [((1, 4), p (1, 4))] =
      some (
        [GateOp.cnot 1 2 (by decide), GateOp.cnot 1 0 (by decide), GateOp.cnot 0 2 (by decide),
         GateOp.cnot 0 4 (by decide), GateOp.cnot 0 3 (by decide), GateOp.cnot 3 4 (by decide),
         GateOp.single 2 (p (2, 6)),
         GateOp.cnot 3 2 (by decide), GateOp.cnot 2 4 (by decide),
         GateOp.single 2 (p (6, 7)),
         GateOp.cnot 0 2 (by decide), GateOp.cnot 4 2 (by decide), GateOp.cnot 3 2 (by decide),
         GateOp.cnot 2 0 (by decide), GateOp.single 4 (p (4, 5))],
        [((1, 4), p (1, 4))]) := by
    refine (plugOneHole_eq_some (by decide) ?_ ?_).trans ?_
    · simp [splitCausalAfter_eq, splitCausalGo_cons, splitCausalGo_nil]
    · simp [GateOp.renameNat_of_ne]
    · simp [splitCausalAfter_eq, splitCausalGo_cons, splitCausalGo_nil, GateOp.renameNat_of_ne,
        GateOp.renameNat_self, GateOp.renameQubit_cnot, GateOp.renameQubit_single]
  rw [h3]
  dsimp only
  rw [combComposeLoop_cons]
  have h4eq := plugOneHole_eq_some
    (C := [GateOp.cnot 1 2 (by decide), GateOp.cnot 1 0 (by decide), GateOp.cnot 0 2 (by decide),
      GateOp.cnot 0 4 (by decide), GateOp.cnot 0 3 (by decide), GateOp.cnot 3 4 (by decide),
      GateOp.single 2 (p (2, 6)),
      GateOp.cnot 3 2 (by decide), GateOp.cnot 2 4 (by decide),
      GateOp.single 2 (p (6, 7)),
      GateOp.cnot 0 2 (by decide), GateOp.cnot 4 2 (by decide), GateOp.cnot 3 2 (by decide),
      GateOp.cnot 2 0 (by decide), GateOp.single 4 (p (4, 5))])
    (q₁ := 1) (q₂ := 4) (U := p (1, 4)) (restH := []) (by decide)
    (by simp [splitCausalAfter_eq, splitCausalGo_cons, splitCausalGo_nil]) (by simp)
  rw [h4eq]
  dsimp only
  rw [List.map_nil, ← List.map_nil (f := fun h => (h, p h)), ← combCompose_eq, combCompose_nil]
  rfl

/-! ### Non-Vacuity Witness on a Non-Complete Topology (`P₄`) -/

/-- The 4-qubit linear path graph `0 - 1 - 2 - 3` (a non-complete connected hardware topology). -/
def path4 : SimpleGraph (Fin 4) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by omega⟩

theorem path4_connected : path4.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ k : Fin 4, path4.Reachable 0 k := by
    intro k
    fin_cases k
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (Or.inl rfl)
    · exact (SimpleGraph.Adj.reachable (Or.inl rfl)).trans
        (SimpleGraph.Adj.reachable (Or.inl rfl) : path4.Reachable 1 2)
    · exact ((SimpleGraph.Adj.reachable (Or.inl rfl)).trans
        (SimpleGraph.Adj.reachable (Or.inl rfl) : path4.Reachable 1 2)).trans
        (SimpleGraph.Adj.reachable (Or.inl rfl) : path4.Reachable 2 3)
  exact (h0 u).symm.trans (h0 v)

theorem path4_not_adj_03 : ¬ path4.Adj 0 3 := by
  intro h; simp [path4] at h

/-- A concrete 4-qubit unrouted mixed circuit containing non-adjacent CNOTs (`0 → 3`, `3 → 1`,
`2 → 0`) interleaved with non-trivial single-qubit gates (`Gate.hadamard`, `Gate.not`). -/
noncomputable def sampleUnroutedCircuit : MixedCircuit (Fin 4) :=
  [GateOp.cnot 0 3 (by decide),
   GateOp.single 3 Gate.hadamard,
   GateOp.cnot 3 1 (by decide),
   GateOp.single 0 Gate.not,
   GateOp.cnot 2 0 (by decide)]

theorem sampleUnroutedCircuit_not_respectsTopology :
    ¬ sampleUnroutedCircuit.RespectsTopology path4 := by
  intro h
  rw [MixedCircuit.respectsTopology_iff] at h
  exact path4_not_adj_03 (h (GateOp.cnot 0 3 (by decide)) (by simp [sampleUnroutedCircuit]))

/-- **Concrete non-degenerate non-vacuity witness**: routing `sampleUnroutedCircuit` onto the
non-complete connected 4-qubit path graph `path4` eliminates all non-local CNOTs while preserving
the exact `4`-qubit unitary on `Cslib.Quantum.Qubits 4`. -/
theorem path4_routing_witness :
    ¬ sampleUnroutedCircuit.RespectsTopology path4 ∧
      (routeCircuit path4 path4_connected sampleUnroutedCircuit).RespectsTopology path4 ∧
      (routeCircuit path4 path4_connected sampleUnroutedCircuit).toQuantumCircuit.matrix =
        sampleUnroutedCircuit.toQuantumCircuit.matrix :=
  ⟨sampleUnroutedCircuit_not_respectsTopology,
   routeCircuit_respectsTopology path4 path4_connected sampleUnroutedCircuit,
   routeCircuit_matrix path4 path4_connected sampleUnroutedCircuit⟩

end Papers.arxiv_2308_16496
