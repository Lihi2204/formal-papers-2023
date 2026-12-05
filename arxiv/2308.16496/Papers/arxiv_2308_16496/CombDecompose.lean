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

public import Papers.arxiv_2308_16496.QuantumComb

/-!
# Comb Schedules, Comb Decomposition (Algorithm 3), and Unitary Equivalence

Formalizes Algorithm 3 (`alg:decomp`) and the schedule-level comb composition theorems of
Ewan Murphy and Aleks Kissinger, *Global Synthesis of CNOT Circuits with Holes*
(`arXiv:2308.16496`, DOI `10.4204/EPTCS.384.5`).

## Main definitions

* `Papers.arxiv_2308_16496.temporalAt`, `Papers.arxiv_2308_16496.temporalAtFin`,
  `Papers.arxiv_2308_16496.logicalOfFin`, `Papers.arxiv_2308_16496.holesRev`:
  temporal-qubit chain schedules and their logical-qubit correspondence.
* `Papers.arxiv_2308_16496.RespectsSchedule`: layered causal-slice structure for a comb.
* `Papers.arxiv_2308_16496.RespectsLogicalTopology`: logical-qubit topology compliance of a comb.
* `Papers.arxiv_2308_16496.combDecompose`, `Papers.arxiv_2308_16496.combDecomposeCnot`:
  Algorithm 3 (`alg:decomp`), cutting out single-qubit gates into a CNOT comb and plugging map.

## Main results

* `Papers.arxiv_2308_16496.combCompose_of_respectsSchedule`: every schedule-respecting circuit
  is a valid comb whose Algorithm 2 composition realizes `contractHolesMatrix` and preserves
  logical topology constraints.
* `Papers.arxiv_2308_16496.combCompose_matrix_eq_of_parityMatrix_eq`: two schedule-respecting
  CNOT combs with identical parity matrices induce the exact same quantum unitary on
  `Cslib.Quantum.Qubits L` under *every* plugging map `p`.
* `Papers.arxiv_2308_16496.combDecompose_isComb`: every pair produced by Algorithm 3 is a
  valid comb (Definition 2.1).
* `Papers.arxiv_2308_16496.combDecompose_roundtrip_matrix`: composing the output of Algorithm 3
  with its returned plugging map recovers the exact quantum unitary of the original circuit.
-/

public section

namespace Papers.arxiv_2308_16496

open Cslib.Quantum Matrix Finset

/-! ### Temporal-Qubit Schedules and Layered Causal Structure -/

/-- The active temporal qubit `t(u)` for logical qubit `u : Fin L` after a reverse-chronological
hole schedule `rsched : List (Fin L)` (where the head of `rsched` is the latest single-qubit gate
cut out, introducing temporal qubit `L + rest.length`). -/
def temporalAt (L : ℕ) : List (Fin L) → Fin L → ℕ
  | [], u => u.1
  | q :: rest, u => if u = q then L + rest.length else temporalAt L rest u

@[simp] theorem temporalAt_nil (L : ℕ) (u : Fin L) : temporalAt L [] u = u.1 := by rfl

@[simp] theorem temporalAt_cons_eq (L : ℕ) (q : Fin L) (rest : List (Fin L)) :
    temporalAt L (q :: rest) q = L + rest.length := by simp [temporalAt]

theorem temporalAt_cons_ne (L : ℕ) {q u : Fin L} (rest : List (Fin L)) (h : u ≠ q) :
    temporalAt L (q :: rest) u = temporalAt L rest u := by simp [temporalAt, h]

/-- The logical qubit `ℓ(x) : Fin L` to which temporal qubit `x : Fin (L + rsched.length)`
belongs. -/
def logicalOfFin (L : ℕ) : (rsched : List (Fin L)) → Fin (L + rsched.length) → Fin L
  | [], x => x
  | q :: rest, x =>
    if hx : x.1 = L + rest.length then q
    else logicalOfFin L rest ⟨x.1, by have := x.2; simp only [List.length_cons] at this; omega⟩

/-- The list of holes `(t_{prev}(q), L + rest.length)` in reverse creation order (latest hole
first), matching Algorithm 2 (`alg:plugging`) and Algorithm 4 (`alg:combsynth`). -/
def holesRev (L : ℕ) : List (Fin L) → List (ℕ × ℕ)
  | [] => []
  | q :: rest => (temporalAt L rest q, L + rest.length) :: holesRev L rest

@[simp] theorem holesRev_nil (L : ℕ) : holesRev L [] = [] := by rfl

@[simp] theorem holesRev_cons (L : ℕ) (q : Fin L) (rest : List (Fin L)) :
    holesRev L (q :: rest) = (temporalAt L rest q, L + rest.length) :: holesRev L rest := by rfl

theorem temporalAt_lt (L : ℕ) (rsched : List (Fin L)) (u : Fin L) :
    temporalAt L rsched u < L + rsched.length := by
  induction rsched with
  | nil => exact u.2
  | cons q rest ih =>
    dsimp only [temporalAt]
    split_ifs
    · simp
    · exact Nat.lt_succ_of_lt ih

theorem temporalAt_injective (L : ℕ) (rsched : List (Fin L)) :
    Function.Injective (temporalAt L rsched) := by
  induction rsched with
  | nil => intro a b h; exact Fin.ext h
  | cons q rest ih =>
    intro a b h
    dsimp only [temporalAt] at h
    split_ifs at h with ha hb
    · exact ha.trans hb.symm
    · exact absurd h.symm (Nat.ne_of_lt (temporalAt_lt L rest b))
    · exact absurd h (Nat.ne_of_lt (temporalAt_lt L rest a))
    · exact ih h

/-- `temporalAt` viewed as a function `Fin L → Fin (L + rsched.length)`. -/
def temporalAtFin (L : ℕ) (rsched : List (Fin L)) (u : Fin L) : Fin (L + rsched.length) :=
  ⟨temporalAt L rsched u, temporalAt_lt L rsched u⟩

@[simp] theorem temporalAtFin_val (L : ℕ) (rsched : List (Fin L)) (u : Fin L) :
    (temporalAtFin L rsched u).1 = temporalAt L rsched u := by rfl

theorem temporalAtFin_injective (L : ℕ) (rsched : List (Fin L)) :
    Function.Injective (temporalAtFin L rsched) :=
  fun _ _ h => temporalAt_injective L rsched (congrArg Fin.val h)

theorem logicalOfFin_temporalAtFin (L : ℕ) (rsched : List (Fin L)) (u : Fin L) :
    logicalOfFin L rsched (temporalAtFin L rsched u) = u := by
  induction rsched with
  | nil => rfl
  | cons q rest ih =>
    dsimp only [logicalOfFin, temporalAtFin]
    by_cases huq : u = q
    · subst huq
      simp [temporalAt]
    · have hval : temporalAt L (q :: rest) u = temporalAt L rest u := by
        simp [temporalAt, huq]
      have hne : temporalAt L (q :: rest) u ≠ L + rest.length := by
        rw [hval]; exact Nat.ne_of_lt (temporalAt_lt L rest u)
      rw [dite_eq_right hne]
      have hfin : (⟨temporalAt L (q :: rest) u, by
          have := temporalAt_lt L (q :: rest) u
          simp only [List.length_cons] at this; omega⟩ : Fin (L + rest.length)) =
          temporalAtFin L rest u := Fin.ext hval
      rw [hfin]
      exact ih

theorem logicalOfFin_castLE (L : ℕ) (q : Fin L) (rest : List (Fin L))
    (x : Fin (L + rest.length)) :
    logicalOfFin L (q :: rest) ⟨x.1, by simp only [List.length_cons]; omega⟩ =
      logicalOfFin L rest x := by
  dsimp only [logicalOfFin]
  rw [dite_eq_right (Nat.ne_of_lt x.2)]

theorem logicalOfFin_last (L : ℕ) (q : Fin L) (rest : List (Fin L)) :
    logicalOfFin L (q :: rest) ⟨L + rest.length, by simp⟩ = q := by
  dsimp only [logicalOfFin]
  rw [dite_eq_left rfl]

/-- Every hole `(a, b)` in `holesRev L rsched` satisfies `a < b < L + rsched.length`. -/
theorem holesRev_lt (L : ℕ) (rsched : List (Fin L)) :
    ∀ h ∈ holesRev L rsched, h.1 < h.2 ∧ h.2 < L + rsched.length := by
  induction rsched with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons q rest ih =>
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact ⟨temporalAt_lt L rest q, by simp⟩
    · obtain ⟨h1, h2⟩ := ih h hh
      exact ⟨h1, by simp; omega⟩

/-- A circuit `C : MixedCircuit ℕ` respects the layered causal schedule `rsched` if it decomposes
into time slices `C_0 ++ C_1 ++ ... ++ C_h` where slice `i` touches only temporal qubits active
at step `i`. -/
def RespectsSchedule (L : ℕ) : List (Fin L) → MixedCircuit ℕ → Prop
  | [], C => ∀ g ∈ C, ∀ x ∈ g.wiresSet, x < L
  | q :: rest, C =>
    ∃ C_pref C_suf, C = C_pref ++ C_suf ∧
      RespectsSchedule L rest C_pref ∧
      ∀ g ∈ C_suf, g.wiresSet ⊆ Finset.univ.image (temporalAt L (q :: rest))

theorem respectsSchedule_nil_iff {L : ℕ} {C : MixedCircuit ℕ} :
    RespectsSchedule L [] C ↔ ∀ g ∈ C, ∀ x ∈ g.wiresSet, x < L := Iff.rfl

theorem respectsSchedule_cons_iff {L : ℕ} {q : Fin L} {rest : List (Fin L)} {C : MixedCircuit ℕ} :
    RespectsSchedule L (q :: rest) C ↔
      ∃ C_pref C_suf, C = C_pref ++ C_suf ∧
        RespectsSchedule L rest C_pref ∧
        ∀ g ∈ C_suf, g.wiresSet ⊆ Finset.univ.image (temporalAt L (q :: rest)) := Iff.rfl

theorem RespectsSchedule.wires_lt {L : ℕ} :
    ∀ {rsched : List (Fin L)} {C : MixedCircuit ℕ},
      RespectsSchedule L rsched C → ∀ g ∈ C, ∀ x ∈ g.wiresSet, x < L + rsched.length
  | [], C, hC, g, hg, x, hx => by simpa using hC g hg x hx
  | q :: rest, C, ⟨C_pref, C_suf, hEq, hpref, hsuf⟩, g, hg, x, hx => by
    rw [hEq] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact Nat.lt_succ_of_lt (hpref.wires_lt g h1 x hx)
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hsuf g h2 hx)
      exact temporalAt_lt L (q :: rest) u

theorem RespectsSchedule.append_slice {L : ℕ} :
    ∀ {rsched : List (Fin L)} {C D : MixedCircuit ℕ},
      RespectsSchedule L rsched C →
      (∀ g ∈ D, g.wiresSet ⊆ Finset.univ.image (temporalAt L rsched)) →
      RespectsSchedule L rsched (C ++ D)
  | [], C, D, hC, hD => by
    intro g hg x hx
    rcases List.mem_append.mp hg with h1 | h2
    · exact hC g h1 x hx
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hD g h2 hx)
      exact u.2
  | q :: rest, C, D, ⟨C_pref, C_suf, hEq, hpref, hsuf⟩, hD => by
    refine ⟨C_pref, C_suf ++ D, by rw [hEq, List.append_assoc], hpref, fun g hg => ?_⟩
    rcases List.mem_append.mp hg with h1 | h2
    · exact hsuf g h1
    · exact hD g h2

/-- Logical-topology condition on a `MixedCircuit ℕ` bounded by `L + rsched.length`: every CNOT
gate connects logical qubits adjacent in `G`. -/
def RespectsLogicalTopology {L : ℕ} (G : SimpleGraph (Fin L)) (rsched : List (Fin L))
    (C : MixedCircuit ℕ) : Prop :=
  ∀ g ∈ C, match g with
    | .cnot c t _ =>
      ∀ (hc : c < L + rsched.length) (ht : t < L + rsched.length),
        G.Adj (logicalOfFin L rsched ⟨c, hc⟩) (logicalOfFin L rsched ⟨t, ht⟩)
    | .single _ _ => True

theorem respectsLogicalTopology_iff {L : ℕ} {G : SimpleGraph (Fin L)} {rsched : List (Fin L)}
    {C : MixedCircuit ℕ} :
    RespectsLogicalTopology G rsched C ↔
      ∀ g ∈ C, match g with
        | .cnot c t _ =>
          ∀ (hc : c < L + rsched.length) (ht : t < L + rsched.length),
            G.Adj (logicalOfFin L rsched ⟨c, hc⟩) (logicalOfFin L rsched ⟨t, ht⟩)
        | .single _ _ => True := Iff.rfl

/-- **Main Comb Composition Theorem for Schedule-Respecting Circuits**:
if `C` respects schedule `rsched`, then for *every* plugging map `p : (ℕ × ℕ) → Gate 1`,
Algorithm 2 (`combCompose C (holesRev L rsched) p`) succeeds (`some C_out`), every gate in
`C_out` has wires `< L`, its `N`-qubit matrix (`N ≥ L + rsched.length`) equals the iterated hole
contraction `contractHolesMatrix`, and if `C` respects `G` on logical qubits then `C_out`
respects `G`. -/
theorem combCompose_of_respectsSchedule {L N : ℕ} {G : SimpleGraph (Fin L)} :
    ∀ (rsched : List (Fin L)), L + rsched.length ≤ N →
      ∀ (C : MixedCircuit ℕ), RespectsSchedule L rsched C →
        RespectsLogicalTopology G rsched C →
        ∀ (p : (ℕ × ℕ) → Gate 1),
      ∃ C_out : MixedCircuit ℕ,
        combCompose C (holesRev L rsched) p = some C_out ∧
        (∀ g ∈ C_out, ∀ x ∈ g.wiresSet, x < L) ∧
        (∀ hlt : ∀ g ∈ C_out, ∀ x ∈ g.wiresSet, x < L,
          (C_out.toFin hlt).RespectsTopology G) ∧
        (MixedCircuit.natCircuitMatrix N C_out : Matrix _ _ ℂ) =
          contractHolesMatrix N ((holesRev L rsched).map fun h => (h, p h))
            (MixedCircuit.natCircuitMatrix N C : Matrix _ _ ℂ) := by
  intro rsched
  induction rsched with
  | nil =>
    intro hLN C hsched htop p
    refine ⟨C, combCompose_nil C p, hsched, fun hlt => ?_, by simp [holesRev]⟩
    exact MixedCircuit.respectsTopology_toFin C hlt fun g hg => by
      have h0 := htop g hg
      cases g with
      | cnot c t hne => exact fun hc ht => h0 hc ht
      | single q U => trivial
  | cons q rest ih =>
    intro hLN C ⟨C_pref, C_suf, hEq, hpref, hsuf⟩ htop p
    subst hEq
    set a : ℕ := temporalAt L rest q
    set b : ℕ := L + rest.length
    have ha_lt_b : a < b := temporalAt_lt L rest q
    have hab : a ≠ b := Nat.ne_of_lt ha_lt_b
    have hb_lt_N : b < N := by simp only [List.length_cons] at hLN; omega
    have ha_lt_N : a < N := lt_trans ha_lt_b hb_lt_N
    have hpref_disj : ∀ g ∈ C_pref, Disjoint g.wiresSet {b} := by
      intro g hg
      rw [Finset.disjoint_singleton_right]
      intro hbmem
      exact Nat.lt_irrefl b (hpref.wires_lt g hg b hbmem)
    have hsplit : splitCausalAfter (C_pref ++ C_suf) b =
        (C_pref ++ (splitCausalGo C_suf {b}).1,
         (splitCausalGo C_suf {b}).2.1,
         (splitCausalGo C_suf {b}).2.2) := by
      rw [splitCausalAfter_eq]
      exact splitCausalGo_append_disjoint C_pref C_suf {b} hpref_disj
    have ha_not_in_img : a ∉ Finset.univ.image (temporalAt L (q :: rest)) := by
      intro hmem
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hmem
      dsimp only [temporalAt] at hu
      by_cases huq : u = q
      · rw [ite_eq_left huq] at hu
        exact hab hu.symm
      · rw [ite_eq_right huq] at hu
        exact huq (temporalAt_injective L rest hu)
    have ha_not_after : a ∉ (splitCausalGo C_suf {b}).2.2 := by
      intro hmem
      have hsub := splitCausalGo_after_subset C_suf {b}
        (Finset.univ.image (temporalAt L (q :: rest))) hsuf hmem
      rcases Finset.mem_union.mp hsub with hbmem | himg
      · exact hab (Finset.mem_singleton.mp hbmem)
      · exact ha_not_in_img himg
    set res := splitCausalGo C_suf {b}
    have hsuf_no_a : ∀ g ∈ res.2.1, a ∉ g.wiresSet := by
      intro g hg hmem
      exact ha_not_after ((splitCausalGo_spec C_suf {b}).2.2.1 g hg hmem)
    let suf' : MixedCircuit ℕ := res.2.1.map (GateOp.renameQubit b a)
    let C' : MixedCircuit ℕ := (C_pref ++ res.1) ++ GateOp.single a (p (a, b)) :: suf'
    have hrest_rename : ((holesRev L rest).map fun h => (h, p h)).map
        (fun ((x, y), W) => ((GateOp.renameNat b a x, GateOp.renameNat b a y), W)) =
        (holesRev L rest).map fun h => (h, p h) := by
      rw [List.map_map]
      refine List.map_congr_left fun h hh => ?_
      obtain ⟨h1, h2⟩ := holesRev_lt L rest h hh
      have hx : h.1 ≠ b := Nat.ne_of_lt (lt_trans h1 h2)
      have hy : h.2 ≠ b := Nat.ne_of_lt h2
      simp [GateOp.renameNat_of_ne hx, GateOp.renameNat_of_ne hy]
    have hno_self : (((holesRev L rest).map fun h => (h, p h)).any
        fun ((x, y), _) => decide (x = y)) = false := by
      rw [List.any_eq_false]
      intro e he
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp he
      obtain ⟨h1, -⟩ := holesRev_lt L rest h hh
      simp [Nat.ne_of_lt h1]
    have hplug : plugOneHole (C_pref ++ C_suf) a b (p (a, b))
        ((holesRev L rest).map fun h => (h, p h)) =
        some (C', (holesRev L rest).map fun h => (h, p h)) := by
      have hp := plugOneHole_eq_some (C := C_pref ++ C_suf) (U := p (a, b))
        (restH := (holesRev L rest).map fun h => (h, p h)) hab
        (by rw [hsplit]; exact ha_not_after) (by rw [hrest_rename]; exact hno_self)
      rw [hsplit, hrest_rename] at hp
      exact hp
    have hC'_sched : RespectsSchedule L rest C' := by
      have hslice : ∀ g ∈ res.1 ++ GateOp.single a (p (a, b)) :: suf',
          g.wiresSet ⊆ Finset.univ.image (temporalAt L rest) := by
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · have hmem : g ∈ C_suf := (splitCausalGo_spec C_suf {b}).2.2.2.1 g h1
          have hdisj : Disjoint g.wiresSet {b} := (splitCausalGo_spec C_suf {b}).2.1 g h1
          intro x hx
          have hximg := hsuf g hmem hx
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hximg
          dsimp only [temporalAt] at hx ⊢
          by_cases huq : u = q
          · rw [ite_eq_left huq] at hx
            exact absurd (by simp : b ∈ ({b} : Finset ℕ)) (Finset.disjoint_left.mp hdisj hx)
          · rw [ite_eq_right huq]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
        · rcases List.mem_cons.mp h2 with rfl | h3
          · intro x hx
            rw [GateOp.wiresSet_single, Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
          · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp h3
            have hmem : g₀ ∈ C_suf := (splitCausalGo_spec C_suf {b}).2.2.2.2.1 g₀ hg₀
            have hsub := GateOp.wiresSet_renameQubit_subset (q₂ := b) (q₁ := a)
              (fun h => hsuf_no_a g₀ hg₀ h.1) (hsuf g₀ hmem)
            refine hsub.trans ?_
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
            · obtain ⟨hxb, hximg⟩ := Finset.mem_erase.mp hx
              obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hximg
              dsimp only [temporalAt] at hxb ⊢
              by_cases huq : u = q
              · rw [ite_eq_left huq] at hxb; exact absurd rfl hxb
              · rw [ite_eq_right huq]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      simpa [C', List.append_assoc] using RespectsSchedule.append_slice hpref hslice
    have hC'_top : RespectsLogicalTopology G rest C' := by
      intro g hg
      have hgate_of_old : ∀ g₀ ∈ C_pref ++ C_suf,
          match g₀ with
          | .cnot c t _ =>
            ∀ (hc : c < L + (q :: rest).length) (ht : t < L + (q :: rest).length),
              G.Adj (logicalOfFin L (q :: rest) ⟨c, hc⟩) (logicalOfFin L (q :: rest) ⟨t, ht⟩)
          | .single _ _ => True := htop
      rcases List.mem_append.mp hg with h1 | h2
      · rcases List.mem_append.mp h1 with hp | hr
        · have hg₀ := hgate_of_old g (List.mem_append_left _ hp)
          cases g with
          | single _ _ => trivial
          | cnot c t hne =>
            intro hc ht
            have h1 := hg₀ (by simp; omega) (by simp; omega)
            rw [logicalOfFin_castLE L q rest ⟨c, hc⟩, logicalOfFin_castLE L q rest ⟨t, ht⟩] at h1
            exact h1
        · have hmem : g ∈ C_suf := (splitCausalGo_spec C_suf {b}).2.2.2.1 g hr
          have hg₀ := hgate_of_old g (List.mem_append_right _ hmem)
          cases g with
          | single _ _ => trivial
          | cnot c t hne =>
            intro hc ht
            have h1 := hg₀ (by simp; omega) (by simp; omega)
            rw [logicalOfFin_castLE L q rest ⟨c, hc⟩, logicalOfFin_castLE L q rest ⟨t, ht⟩] at h1
            exact h1
      · rcases List.mem_cons.mp h2 with rfl | hs
        · trivial
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hs
          have hmem : g₀ ∈ C_suf := (splitCausalGo_spec C_suf {b}).2.2.2.2.1 g₀ hg₀
          have hg₀top := hgate_of_old g₀ (List.mem_append_right _ hmem)
          have hglt : ∀ x ∈ g₀.wiresSet, x < L + (q :: rest).length := fun x hx => by
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hsuf g₀ hmem hx)
            exact temporalAt_lt L (q :: rest) u
          cases g₀ with
          | single _ _ =>
            rw [GateOp.renameQubit_single]
            trivial
          | cnot c t hne =>
            have hne' := GateOp.renameQubit_cnot_of_not_both (q₂ := b) (q₁ := a) hne
              (fun h => hsuf_no_a _ hg₀ (by simp [h.1]))
            rw [GateOp.renameQubit_cnot hne hne']
            intro hc' ht'
            have hc : c < L + (q :: rest).length := hglt c (by simp)
            have ht : t < L + (q :: rest).length := hglt t (by simp)
            have hadj := hg₀top hc ht
            have hmap : ∀ (x : ℕ) (hx : x < L + (q :: rest).length)
                (hx' : GateOp.renameNat b a x < L + rest.length),
                logicalOfFin L rest ⟨GateOp.renameNat b a x, hx'⟩ =
                  logicalOfFin L (q :: rest) ⟨x, hx⟩ := by
              intro x hx hx'
              by_cases hxb : x = b
              · subst hxb
                simp only [GateOp.renameNat_self]
                rw [logicalOfFin_last L q rest]
                exact logicalOfFin_temporalAtFin L rest q
              · simp only [GateOp.renameNat_of_ne hxb]
                have hlt : x < L + rest.length := by
                  simp only [List.length_cons] at hx; omega
                exact (logicalOfFin_castLE L q rest ⟨x, hlt⟩).symm
            rw [hmap c hc hc', hmap t ht ht']
            exact hadj
    obtain ⟨C_out, hcomp, hlt_out, htop_out, hmat_out⟩ :=
      ih (by simp only [List.length_cons] at hLN; omega) C' hC'_sched hC'_top p
    refine ⟨C_out, ?_, hlt_out, htop_out, ?_⟩
    · rw [holesRev, combCompose_cons, hplug]
      dsimp only
      rw [← combCompose_eq]
      exact hcomp
    · rw [holesRev, List.map_cons, contractHolesMatrix_cons_of_lt ha_lt_N hb_lt_N, hmat_out]
      congr 1
      have hpre_no_b : ∀ g ∈ C_pref ++ res.1, b ∉ g.wiresSet := by
        intro g hg hbm
        rcases List.mem_append.mp hg with h1 | h2
        · exact Finset.disjoint_left.mp (hpref_disj g h1) hbm (by simp)
        · exact Finset.disjoint_left.mp ((splitCausalGo_spec C_suf {b}).2.1 g h2) hbm (by simp)
      have hsuf_ltN : ∀ g ∈ res.2.1, ∀ x ∈ g.wiresSet, x < N := by
        intro g hg x hx
        have hmem : g ∈ C_suf := (splitCausalGo_spec C_suf {b}).2.2.2.2.1 g hg
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (hsuf g hmem hx)
        exact lt_of_lt_of_le (temporalAt_lt L (q :: rest) u) hLN
      have hplug_mat := natCircuitMatrix_plug_eq_contract (N := N)
        (a := ⟨a, ha_lt_N⟩) (b := ⟨b, hb_lt_N⟩) (fun h => hab (congrArg Fin.val h))
        (p (a, b)) (C_pref ++ res.1) res.2.1 hpre_no_b hsuf_ltN hsuf_no_a
      have hcomm : CommuteEquiv (C_pref ++ C_suf) ((C_pref ++ res.1) ++ res.2.1) := by
        rw [List.append_assoc]
        exact CommuteEquiv.append_left_congr C_pref (splitCausalGo_spec C_suf {b}).2.2.2.2.2
      rw [hplug_mat, CommuteEquiv.natCircuitMatrix_eq N hcomm]

/-- Every schedule-respecting circuit satisfies `RespectsLogicalTopology ⊤`. -/
theorem RespectsSchedule.respectsLogicalTopology_top {L : ℕ} :
    ∀ {rsched : List (Fin L)} {C : MixedCircuit ℕ},
      RespectsSchedule L rsched C → RespectsLogicalTopology (⊤ : SimpleGraph (Fin L)) rsched C
  | [], C, hC => by
    intro g hg
    cases g with
    | single _ _ => trivial
    | cnot c t hne =>
      intro hc ht
      simp only [SimpleGraph.top_adj, ne_eq, logicalOfFin, Fin.mk.injEq]
      exact hne
  | q :: rest, C, ⟨C_pref, C_suf, hEq, hpref, hsuf⟩ => by
    subst hEq
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · have hp := hpref.respectsLogicalTopology_top g h1
      cases g with
      | single _ _ => trivial
      | cnot c t hne =>
        intro hc ht
        have hc' : c < L + rest.length := hpref.wires_lt _ h1 c (by simp)
        have ht' : t < L + rest.length := hpref.wires_lt _ h1 t (by simp)
        have := hp hc' ht'
        rwa [logicalOfFin_castLE L q rest ⟨c, hc'⟩, logicalOfFin_castLE L q rest ⟨t, ht'⟩]
    · cases g with
      | single _ _ => trivial
      | cnot c t hne =>
        intro hc ht
        have hc_mem : c ∈ (GateOp.cnot c t hne).wiresSet := by simp
        have ht_mem : t ∈ (GateOp.cnot c t hne).wiresSet := by simp
        obtain ⟨u, -, huc⟩ := Finset.mem_image.mp (hsuf _ h2 hc_mem)
        obtain ⟨v, -, hvt⟩ := Finset.mem_image.mp (hsuf _ h2 ht_mem)
        have hlu : logicalOfFin L (q :: rest) ⟨c, hc⟩ = u := by
          have : (⟨c, hc⟩ : Fin (L + (q :: rest).length)) = temporalAtFin L (q :: rest) u :=
            Fin.ext huc.symm
          rw [this, logicalOfFin_temporalAtFin]
        have hlv : logicalOfFin L (q :: rest) ⟨t, ht⟩ = v := by
          have : (⟨t, ht⟩ : Fin (L + (q :: rest).length)) = temporalAtFin L (q :: rest) v :=
            Fin.ext hvt.symm
          rw [this, logicalOfFin_temporalAtFin]
        rw [SimpleGraph.top_adj, hlu, hlv]
        intro huv
        exact hne (huc.symm.trans (huv ▸ hvt))

/-- Every schedule-respecting circuit is a valid comb (Definition 2.1). -/
theorem RespectsSchedule.isComb {L : ℕ} {rsched : List (Fin L)} {C : MixedCircuit ℕ}
    (h : RespectsSchedule L rsched C) : IsComb C (holesRev L rsched) := by
  rw [isComb_iff]
  intro p
  obtain ⟨C_out, hcomp, -, -, -⟩ := combCompose_of_respectsSchedule (N := L + rsched.length)
    (G := ⊤) rsched (le_refl _) C h h.respectsLogicalTopology_top p
  simp [hcomp]

/-- Two schedule-respecting CNOT combs with identical parity matrices produce the exact same
quantum unitary on `Cslib.Quantum.Qubits L` under *every* plugging map `p`. -/
theorem combCompose_matrix_eq_of_parityMatrix_eq {L : ℕ} (rsched : List (Fin L))
    (C₁ C₂ : CnotCircuit (L + rsched.length))
    (h₁ : RespectsSchedule L rsched C₁.toNatCircuit)
    (h₂ : RespectsSchedule L rsched C₂.toNatCircuit)
    (hpar : C₁.parityMatrix = C₂.parityMatrix)
    (p : (ℕ × ℕ) → Gate 1) :
    ∃ (out₁ out₂ : MixedCircuit ℕ)
      (hlt₁ : ∀ g ∈ out₁, ∀ x ∈ g.wiresSet, x < L)
      (hlt₂ : ∀ g ∈ out₂, ∀ x ∈ g.wiresSet, x < L),
      combCompose C₁.toNatCircuit (holesRev L rsched) p = some out₁ ∧
      combCompose C₂.toNatCircuit (holesRev L rsched) p = some out₂ ∧
      (out₁.toFin hlt₁).toQuantumCircuit.matrix = (out₂.toFin hlt₂).toQuantumCircuit.matrix := by
  obtain ⟨out₁, hcomp₁, hlt₁, -, hmat₁⟩ := combCompose_of_respectsSchedule (N := L + rsched.length)
    (G := ⊤) rsched (le_refl _) C₁.toNatCircuit h₁ h₁.respectsLogicalTopology_top p
  obtain ⟨out₂, hcomp₂, hlt₂, -, hmat₂⟩ := combCompose_of_respectsSchedule (N := L + rsched.length)
    (G := ⊤) rsched (le_refl _) C₂.toNatCircuit h₂ h₂.respectsLogicalTopology_top p
  refine ⟨out₁, out₂, hlt₁, hlt₂, hcomp₁, hcomp₂, ?_⟩
  rw [← MixedCircuit.natCircuitMatrix_eq_toFin out₁ hlt₁,
    ← MixedCircuit.natCircuitMatrix_eq_toFin out₂ hlt₂]
  refine MixedCircuit.natCircuitMatrix_eq_of_castLE (Nat.le_add_right L rsched.length) hlt₁ hlt₂ ?_
  apply Subtype.ext
  rw [hmat₁, hmat₂]
  have hcm : MixedCircuit.natCircuitMatrix (L + rsched.length) C₁.toNatCircuit =
      MixedCircuit.natCircuitMatrix (L + rsched.length) C₂.toNatCircuit := by
    rw [CnotCircuit.natCircuitMatrix_toNatCircuit, CnotCircuit.natCircuitMatrix_toNatCircuit]
    exact (CnotCircuit.matrix_eq_iff_parityMatrix_eq C₁ C₂).mpr hpar
  rw [hcm]

/-! ### Pushing top-slice gates through iterated hole contraction -/

/-- Map a logical gate `g : GateOp (Fin L)` onto the active temporal wires `temporalAt L rsched`.
-/
def liftGateToSchedule {L : ℕ} (rsched : List (Fin L)) : GateOp (Fin L) → GateOp ℕ
  | .cnot c t h =>
    GateOp.cnot (temporalAt L rsched c) (temporalAt L rsched t)
      (fun heq => h (temporalAt_injective L rsched heq))
  | .single q U => GateOp.single (temporalAt L rsched q) U

/-- Pulling a single gate `g` (not touching wire `a`) out of `contractHoleMatrix N a b W` renames
`b ↦ a` in `g`. -/
theorem contractHoleMatrix_mul_left {N : ℕ} {a b : Fin N} (hab : a ≠ b) (W : Gate 1)
    (g : GateOp ℕ) (hg_lt : ∀ q ∈ g.wiresSet, q < N) (hg_no_a : a.1 ∉ g.wiresSet)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    let g' : GateOp ℕ := g.renameQubit b.1 a.1
    contractHoleMatrix N a b W
        (((g.toPlacedGateNat N).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * M) =
      ((g'.toPlacedGateNat N).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        contractHoleMatrix N a b W M := by
  intro g'
  have hg'_no_b : b.1 ∉ g'.wiresSet := by
    intro hb
    have hsub := GateOp.wiresSet_renameQubit_subset (fun h => hg_no_a h.1)
      (Finset.Subset.refl g.wiresSet) hb
    simp only [Finset.mem_insert, Finset.mem_erase] at hsub
    rcases hsub with heq | ⟨hne, -⟩
    · exact hab (Fin.ext heq.symm)
    · exact hne rfl
  have hg'_swap : ∀ y z : Fin N → Bool,
      ((g'.toPlacedGateNat N).matrix : Matrix _ _ ℂ) y z =
        ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
          (y ∘ Equiv.swap a b) (z ∘ Equiv.swap a b) := by
    intro y z
    have h := natCircuitMatrix_rename_eq_swap (a := a) (b := b) [g]
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hg_lt)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hg_no_a) y z
    simpa [g', MixedCircuit.natCircuitMatrix_cons, MixedCircuit.natCircuitMatrix_nil] using h
  have hg_no_a_mat : ∀ y z : Fin N → Bool,
      ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ) y z =
        if y a = z a then
          ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
            (Function.update y a false) (Function.update z a false)
        else 0 := by
    intro y z
    have h := natCircuitMatrix_notMem_apply (N := N) (C := [g]) (q := a)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hg_no_a) y z
    simpa [MixedCircuit.natCircuitMatrix_cons, MixedCircuit.natCircuitMatrix_nil] using h
  have hg'_no_b_mat : ∀ y z : Fin N → Bool,
      ((g'.toPlacedGateNat N).matrix : Matrix _ _ ℂ) y z =
        if y b = z b then
          ((g'.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
            (Function.update y b false) (Function.update z b false)
        else 0 := by
    intro y z
    have h := natCircuitMatrix_notMem_apply (N := N) (C := [g']) (q := b)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hg'_no_b) y z
    simpa [MixedCircuit.natCircuitMatrix_cons, MixedCircuit.natCircuitMatrix_nil] using h
  ext y x
  rw [Matrix.mul_apply, contractHoleMatrix_apply]
  simp_rw [contractHoleMatrix_apply]
  by_cases hyb : y b = x b
  · rw [ite_eq_left hyb]
    have hrhs_eq : ∑ z : Fin N → Bool,
          ((g'.toPlacedGateNat N).matrix : Matrix _ _ ℂ) y z *
            (if z b = x b then
              ∑ u : Bool, ∑ v : Bool,
                (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => u) *
                  M (Function.update (Function.update z a u) b (z a)) (Function.update x b v)
            else 0) =
        ∑ u : Bool, ∑ v : Bool,
          (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => u) *
            ∑ w : Fin N → Bool,
              ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
                (Function.update (Function.update y a u) b (y a)) w *
                M w (Function.update x b v) := by
      have hterm : ∀ z : Fin N → Bool,
          ((g'.toPlacedGateNat N).matrix : Matrix _ _ ℂ) y z *
            (if z b = x b then
              ∑ u : Bool, ∑ v : Bool,
                (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => u) *
                  M (Function.update (Function.update z a u) b (z a)) (Function.update x b v)
            else 0) =
          ∑ u : Bool, ∑ v : Bool,
            (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => v) (fun _ => u) *
              (if z b = x b then
                ((g'.toPlacedGateNat N).matrix : Matrix _ _ ℂ) y z *
                  M (Function.update (Function.update z a u) b (z a)) (Function.update x b v)
              else 0) := by
        intro z
        split_ifs
        · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => by ring
        · simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      have hfilt : ∑ w : Fin N → Bool,
            ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
              (Function.update (Function.update y a u) b (y a)) w *
              M w (Function.update x b v) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin N → Bool => w a = u),
            ((g.toPlacedGateNat N).matrix : Matrix _ _ ℂ)
              (Function.update (Function.update y a u) b (y a)) w *
              M w (Function.update x b v) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hwa : w a = u
        · rw [ite_eq_left hwa]
        · rw [ite_eq_right hwa, hg_no_a_mat]
          have hya : Function.update (Function.update y a u) b (y a) a = u := by simp [hab]
          rw [hya, ite_eq_right (Ne.symm hwa), zero_mul]
      rw [hfilt]
      refine Finset.sum_nbij'
        (fun z => Function.update (Function.update z a u) b (z a))
        (fun w => Function.update (Function.update w a (w b)) b (x b))
        (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hab]⟩)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun z hz => by
          have hzb : z b = x b := (Finset.mem_filter.mp hz).2
          funext j
          by_cases hjb : j = b
          · subst hjb; simp [hzb]
          · by_cases hja : j = a
            · subst hja; simp [hab]
            · simp [hja, hjb])
        (fun w hw => by
          have hwa : w a = u := (Finset.mem_filter.mp hw).2
          funext j
          by_cases hjb : j = b
          · subst hjb; simp [hab]
          · by_cases hja : j = a
            · subst hja; simp [hab, hwa]
            · simp [hja, hjb])
        (fun z hz => by
          have hzb : z b = x b := (Finset.mem_filter.mp hz).2
          congr 1
          rw [hg'_swap, hg_no_a_mat (y ∘ Equiv.swap a b),
            hg_no_a_mat (Function.update (Function.update y a u) b (y a))]
          have h1 : (y ∘ Equiv.swap a b) a = (z ∘ Equiv.swap a b) a := by simp [hyb, hzb]
          have h2 : Function.update (Function.update y a u) b (y a) a =
              Function.update (Function.update z a u) b (z a) a := by simp [hab]
          rw [ite_eq_left h1, ite_eq_left h2]
          refine congrArg₂ (GateOp.toPlacedGateNat N g).matrix.val ?_ ?_ <;>
            (funext j; by_cases hja : j = a <;> by_cases hjb : j = b <;>
              simp [hja, hjb, hab.symm, Equiv.swap_apply_of_ne_of_ne]))
    rw [hrhs_eq]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_apply]
  · rw [ite_eq_right hyb]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [hg'_no_b_mat y z]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) hyb
    · simp
    · simp
    · simp

/-- Pulling `liftGateToSchedule rsched g` out of `contractHolesMatrix` over `holesRev L rsched`
maps it down to the logical gate `g.toNat`. -/
private theorem contractHolesMatrix_mul_liftGate {L N : ℕ} :
    ∀ (rsched : List (Fin L)), L + rsched.length ≤ N → ∀ (p : (ℕ × ℕ) → Gate 1)
      (g : GateOp (Fin L)) (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      contractHolesMatrix N ((holesRev L rsched).map fun h => (h, p h))
          ((((liftGateToSchedule rsched g).toPlacedGateNat N).matrix :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * M) =
        (((g.toNat.toPlacedGateNat N).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
          contractHolesMatrix N ((holesRev L rsched).map fun h => (h, p h)) M := by
  intro rsched
  induction rsched with
  | nil =>
    intro _ _ g M
    have heq : liftGateToSchedule [] g = g.toNat := by
      cases g <;> simp [liftGateToSchedule, temporalAt]
    simp [holesRev, heq]
  | cons q rest ih =>
    intro hLN p g M
    set a : ℕ := temporalAt L rest q
    set b : ℕ := L + rest.length
    have ha_lt_b : a < b := temporalAt_lt L rest q
    have hb_lt_N : b < N := by simp only [List.length_cons] at hLN; omega
    have ha_lt_N : a < N := lt_trans ha_lt_b hb_lt_N
    have hab : (⟨a, ha_lt_N⟩ : Fin N) ≠ ⟨b, hb_lt_N⟩ :=
      fun h => Nat.ne_of_lt ha_lt_b (congrArg Fin.val h)
    have hg_lt : ∀ x ∈ (liftGateToSchedule (q :: rest) g).wiresSet, x < N := by
      cases g with
      | cnot c t h =>
        intro x hx
        simp only [liftGateToSchedule, GateOp.wiresSet_cnot, Finset.mem_insert,
          Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact lt_of_lt_of_le (temporalAt_lt L (q :: rest) c) hLN
        · exact lt_of_lt_of_le (temporalAt_lt L (q :: rest) t) hLN
      | single u U =>
        intro x hx
        simp only [liftGateToSchedule, GateOp.wiresSet_single, Finset.mem_singleton] at hx
        subst hx
        exact lt_of_lt_of_le (temporalAt_lt L (q :: rest) u) hLN
    have hta_ne : ∀ u : Fin L, temporalAt L (q :: rest) u ≠ a := by
      intro u hu
      dsimp only [temporalAt] at hu
      by_cases huq : u = q
      · rw [ite_eq_left huq] at hu; exact Nat.ne_of_lt ha_lt_b hu.symm
      · rw [ite_eq_right huq] at hu; exact huq (temporalAt_injective L rest hu)
    have hg_no_a : a ∉ (liftGateToSchedule (q :: rest) g).wiresSet := by
      cases g with
      | cnot c t h =>
        simp only [liftGateToSchedule, GateOp.wiresSet_cnot, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨(hta_ne c).symm, (hta_ne t).symm⟩
      | single u U =>
        simp only [liftGateToSchedule, GateOp.wiresSet_single, Finset.mem_singleton]
        exact (hta_ne u).symm
    have hren : (liftGateToSchedule (q :: rest) g).renameQubit b a =
        liftGateToSchedule rest g := by
      have hstep : ∀ u : Fin L, GateOp.renameNat b a (temporalAt L (q :: rest) u) =
          temporalAt L rest u := by
        intro u
        by_cases huq : u = q
        · subst huq; simp [temporalAt, a, b]
        · have hne : temporalAt L rest u ≠ b := Nat.ne_of_lt (temporalAt_lt L rest u)
          simp [temporalAt, huq, GateOp.renameNat_of_ne hne]
      cases g with
      | cnot c t h =>
        have hne' := GateOp.renameQubit_cnot_of_not_both (q₂ := b) (q₁ := a)
          (fun heq => h (temporalAt_injective L (q :: rest) heq))
          (fun h1 => hg_no_a (by simp [liftGateToSchedule, h1.1]))
        simp only [liftGateToSchedule]
        rw [GateOp.renameQubit_cnot _ hne']
        congr 1 <;> exact hstep _
      | single u U =>
        simp only [liftGateToSchedule, GateOp.renameQubit_single]
        congr 1
        exact hstep u
    rw [holesRev, List.map_cons, contractHolesMatrix_cons_of_lt ha_lt_N hb_lt_N,
      contractHolesMatrix_cons_of_lt ha_lt_N hb_lt_N]
    rw [contractHoleMatrix_mul_left hab (p (a, b)) (liftGateToSchedule (q :: rest) g)
      hg_lt hg_no_a M, hren]
    exact ih (by simp only [List.length_cons] at hLN; omega) p g _

/-! ### Algorithm 3 (`alg:decomp`): Comb Decomposition and Correctness -/

/-- State maintained while traversing the input circuit in Algorithm 3 (`alg:decomp`). -/
structure DecompState (L : ℕ) where
  /-- Reverse-chronological schedule of single-qubit gates cut out so far. -/
  rsched : List (Fin L)
  /-- Accumulated CNOT-only comb circuit on temporal qubits `{0, ..., L + rsched.length - 1}`. -/
  combCircuit : MixedCircuit ℕ
  /-- Plugging map assigning each created hole `(t(q), q')` its original single-qubit gate. -/
  plugMap : (ℕ × ℕ) → Gate 1

/-- Single gate step of Algorithm 3 (`alg:decomp`, lines 616–620). -/
def combDecomposeStep {L : ℕ} (st : DecompState L) : GateOp (Fin L) → DecompState L
  | .cnot c t h =>
    ⟨st.rsched, st.combCircuit ++ [liftGateToSchedule st.rsched (.cnot c t h)], st.plugMap⟩
  | .single q U =>
    let hole : ℕ × ℕ := (temporalAt L st.rsched q, L + st.rsched.length)
    ⟨q :: st.rsched, st.combCircuit, Function.update st.plugMap hole U⟩

/-- **Algorithm 3 (`alg:decomp`, Comb decomposition)**: cuts out every non-CNOT single-qubit gate
from `C' : MixedCircuit (Fin L)`, producing a CNOT-only circuit on `L + rsched.length` temporal
qubits, the hole list `holesRev L rsched`, and the plugging map `plugMap`. -/
def combDecompose (L : ℕ) (C' : MixedCircuit (Fin L)) : DecompState L :=
  C'.foldl combDecomposeStep ⟨[], [], fun _ => 1⟩

/-- Every gate in a circuit is a CNOT gate. -/
def IsCnotOnly (C : MixedCircuit ℕ) : Prop :=
  ∀ g ∈ C, match g with | .cnot _ _ _ => True | .single _ _ => False

/-- Convert a bounded CNOT-only `MixedCircuit ℕ` into a `CnotCircuit T`. -/
def toCnotCircuit (T : ℕ) : (C : MixedCircuit ℕ) → IsCnotOnly C →
    (∀ g ∈ C, ∀ x ∈ g.wiresSet, x < T) → CnotCircuit T
  | [], _, _ => []
  | .cnot c t h :: rest, hcnot, hlt =>
    let g : CnotGate T := ⟨⟨c, hlt _ List.mem_cons_self c (by simp)⟩,
      ⟨t, hlt _ List.mem_cons_self t (by simp)⟩, fun heq => h (congrArg Fin.val heq)⟩
    g :: toCnotCircuit T rest (fun x hx => hcnot x (List.mem_cons_of_mem _ hx))
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
  | .single _ _ :: _, hcnot, _ => absurd (hcnot _ List.mem_cons_self) id

theorem toCnotCircuit_toNatCircuit (T : ℕ) :
    ∀ (C : MixedCircuit ℕ) (hcnot : IsCnotOnly C) (hlt : ∀ g ∈ C, ∀ x ∈ g.wiresSet, x < T),
      (toCnotCircuit T C hcnot hlt).toNatCircuit = C
  | [], _, _ => by simp [toCnotCircuit]
  | .cnot c t h :: rest, hcnot, hlt => by
    simp only [toCnotCircuit, CnotCircuit.toNatCircuit_cons]
    congr 1
    exact toCnotCircuit_toNatCircuit T rest _ _
  | .single _ _ :: _, hcnot, _ => absurd (hcnot _ List.mem_cons_self) id

/-- Structural invariants of Algorithm 3 (`combDecompose`): the output circuit is CNOT-only and
respects its hole schedule `rsched`. -/
theorem combDecompose_invariants (L : ℕ) (C' : MixedCircuit (Fin L)) :
    let st := combDecompose L C'
    IsCnotOnly st.combCircuit ∧ RespectsSchedule L st.rsched st.combCircuit := by
  induction C' using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | append_singleton C' g ih =>
    unfold combDecompose at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := C'.foldl combDecomposeStep ⟨[], [], fun _ => 1⟩
    obtain ⟨hcnot, hsched⟩ := ih
    cases g with
    | cnot c t h =>
      dsimp only [combDecomposeStep]
      refine ⟨fun x hx => ?_, RespectsSchedule.append_slice hsched fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hcnot x h1
        · rw [List.mem_singleton.mp h2]; trivial
      · rw [List.mem_singleton.mp hx]
        intro y hy
        simp only [liftGateToSchedule, GateOp.wiresSet_cnot, Finset.mem_insert,
          Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    | single q U =>
      dsimp only [combDecomposeStep]
      exact ⟨hcnot, ⟨st.combCircuit, [], by simp, hsched, fun _ h => absurd h List.not_mem_nil⟩⟩

/-- **Theorem (Section 2.3, line 603)**: Every pair `(C, H)` obtained by Algorithm 3
(`combDecompose`) is a valid comb (`IsComb`, Definition 2.1) — Algorithm 2 succeeds for *every*
plugging map `p`. -/
theorem combDecompose_isComb (L : ℕ) (C' : MixedCircuit (Fin L)) :
    let st := combDecompose L C'
    IsComb st.combCircuit (holesRev L st.rsched) :=
  (combDecompose_invariants L C').2.isComb

/-- The CNOT circuit on `L + (combDecompose L C').rsched.length` temporal qubits produced by
Algorithm 3. -/
def combDecomposeCnot (L : ℕ) (C' : MixedCircuit (Fin L)) :
    CnotCircuit (L + (combDecompose L C').rsched.length) :=
  toCnotCircuit (L + (combDecompose L C').rsched.length)
    (combDecompose L C').combCircuit
    (combDecompose_invariants L C').1
    (combDecompose_invariants L C').2.wires_lt

theorem combDecomposeCnot_toNatCircuit (L : ℕ) (C' : MixedCircuit (Fin L)) :
    (combDecomposeCnot L C').toNatCircuit = (combDecompose L C').combCircuit :=
  toCnotCircuit_toNatCircuit _ _ _ _

/-- Key algebraic round-trip invariant for Algorithm 3 at any register size `N ≥ L + rsched.length`.
-/
private theorem combDecompose_contract_eq (L : ℕ) (C' : MixedCircuit (Fin L)) :
    ∀ (N : ℕ), L + (combDecompose L C').rsched.length ≤ N →
      let st := combDecompose L C'
      contractHolesMatrix N ((holesRev L st.rsched).map fun h => (h, st.plugMap h))
          (MixedCircuit.natCircuitMatrix N st.combCircuit : Matrix _ _ ℂ) =
        (MixedCircuit.natCircuitMatrix N C'.toNat : Matrix _ _ ℂ) := by
  induction C' using List.reverseRecOn with
  | nil =>
    intro N _
    simp [combDecompose]
  | append_singleton C' g ih =>
    intro N hLN
    have hfold : combDecompose L (C' ++ [g]) = combDecomposeStep (combDecompose L C') g := by
      unfold combDecompose
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold] at hLN ⊢
    set st := combDecompose L C'
    cases g with
    | cnot c t h =>
      dsimp only [combDecomposeStep] at hLN ⊢
      rw [MixedCircuit.natCircuitMatrix_append, MixedCircuit.natCircuitMatrix_cons,
        MixedCircuit.natCircuitMatrix_nil, one_mul, Submonoid.coe_mul]
      rw [contractHolesMatrix_mul_liftGate st.rsched hLN st.plugMap (.cnot c t h),
        ih N hLN]
      simp [MixedCircuit.toNat_append, MixedCircuit.natCircuitMatrix_append,
        MixedCircuit.natCircuitMatrix_cons]
    | single q U =>
      dsimp only [combDecomposeStep] at hLN ⊢
      have hLN' : L + st.rsched.length ≤ N := by simp only [List.length_cons] at hLN; omega
      set a : ℕ := temporalAt L st.rsched q
      set b : ℕ := L + st.rsched.length
      have ha_lt_b : a < b := temporalAt_lt L st.rsched q
      have hb_lt_N : b < N := by simp only [List.length_cons] at hLN; omega
      have ha_lt_N : a < N := lt_trans ha_lt_b hb_lt_N
      have hab : (⟨a, ha_lt_N⟩ : Fin N) ≠ ⟨b, hb_lt_N⟩ :=
        fun heq => Nat.ne_of_lt ha_lt_b (congrArg Fin.val heq)
      have hmap_rest : (holesRev L st.rsched).map
            (fun h => (h, Function.update st.plugMap (a, b) U h)) =
          (holesRev L st.rsched).map fun h => (h, st.plugMap h) := by
        refine List.map_congr_left fun h hh => ?_
        have hne : h ≠ (a, b) := fun heq => by
          have := (holesRev_lt L st.rsched h hh).2
          rw [heq] at this
          exact Nat.lt_irrefl b this
        simp [hne]
      rw [holesRev, List.map_cons]
      change contractHolesMatrix N (((a, b), Function.update st.plugMap (a, b) U (a, b)) ::
          ((holesRev L st.rsched).map fun h => (h, Function.update st.plugMap (a, b) U h)))
          (MixedCircuit.natCircuitMatrix N st.combCircuit : Matrix _ _ ℂ) = _
      rw [Function.update_self, hmap_rest, contractHolesMatrix_cons_of_lt ha_lt_N hb_lt_N]
      have hno_b : ∀ g₀ ∈ st.combCircuit, b ∉ g₀.wiresSet := by
        intro g₀ hg₀ hbmem
        exact Nat.lt_irrefl b ((combDecompose_invariants L C').2.wires_lt g₀ hg₀ b hbmem)
      have hplug := natCircuitMatrix_plug_eq_contract (N := N) (a := ⟨a, ha_lt_N⟩)
        (b := ⟨b, hb_lt_N⟩) hab U st.combCircuit [] hno_b
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
      simp only [List.append_nil, List.map_nil] at hplug
      rw [← hplug, MixedCircuit.natCircuitMatrix_append, MixedCircuit.natCircuitMatrix_cons,
        MixedCircuit.natCircuitMatrix_nil, one_mul, Submonoid.coe_mul]
      change contractHolesMatrix N ((holesRev L st.rsched).map fun h => (h, st.plugMap h))
          ((((liftGateToSchedule st.rsched (.single q U)).toPlacedGateNat N).matrix :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            (MixedCircuit.natCircuitMatrix N st.combCircuit : Matrix _ _ ℂ)) = _
      rw [contractHolesMatrix_mul_liftGate st.rsched hLN' st.plugMap (.single q U), ih N hLN']
      simp [MixedCircuit.toNat_append, MixedCircuit.natCircuitMatrix_append,
        MixedCircuit.natCircuitMatrix_cons]

/-- **Round-trip soundness of Algorithms 2 and 3**: decomposing any mixed circuit `C'` via
Algorithm 3 (`combDecompose`) and recomposing the resulting comb with its returned plugging map
via Algorithm 2 (`combCompose`) succeeds and reproduces the exact quantum unitary of `C'` on
`Cslib.Quantum.Qubits L`. -/
theorem combDecompose_roundtrip_matrix (L : ℕ) (C' : MixedCircuit (Fin L)) :
    let st := combDecompose L C'
    ∃ (C_out : MixedCircuit ℕ) (hlt : ∀ g ∈ C_out, ∀ x ∈ g.wiresSet, x < L),
      combCompose st.combCircuit (holesRev L st.rsched) st.plugMap = some C_out ∧
      (C_out.toFin hlt).toQuantumCircuit.matrix = C'.toQuantumCircuit.matrix := by
  set st := combDecompose L C'
  have hsched := (combDecompose_invariants L C').2
  obtain ⟨C_out, hcomp, hlt, -, hmat⟩ := combCompose_of_respectsSchedule
    (N := L + st.rsched.length) (G := ⊤) st.rsched (le_refl _)
    st.combCircuit hsched hsched.respectsLogicalTopology_top st.plugMap
  refine ⟨C_out, hlt, hcomp, ?_⟩
  rw [← MixedCircuit.natCircuitMatrix_eq_toFin C_out hlt, ← MixedCircuit.natCircuitMatrix_toNat C']
  refine MixedCircuit.natCircuitMatrix_eq_of_castLE (Nat.le_add_right L st.rsched.length)
    hlt (MixedCircuit.mem_toNat_wires_lt C') ?_
  apply Subtype.ext
  rw [hmat, combDecompose_contract_eq L C' (L + st.rsched.length) (le_refl _)]

end Papers.arxiv_2308_16496
