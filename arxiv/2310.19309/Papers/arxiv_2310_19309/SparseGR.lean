module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Andreea-Iulia
   Lefterovici, Antonio F. Rotundo, "A simple quantum algorithm to efficiently prepare sparse
   states", arXiv:2310.19309, https://arxiv.org/abs/2310.19309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19309.GroverRudolph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover–Rudolph for Sparse Vectors (`FindSparseAngles`, Section 3)

Formalization of Section 3 (`sec:sparse-gr`, `alg:sparseAngles`, `main.tex:231-314`) of
Ramacciotti, Lefterovici, and Rotundo (`arXiv:2310.19309`).

## Main definitions

* `SparseVector`: sorted sparse representation `(λ, φ)` of a vector `ψ ∈ ℂ^{2^n}` with `d`
  nonzero entries (`main.tex:238-241`).
* `sparseCoarseStep`, `sparseCoarseVector`, `findSparseAnglesLayer`: single-pass linear
  sparse coarse-graining and angle extraction (`alg:sparseAngles`, `main.tex:255-285`,
  including `k = 0` and exact handling of odd-only entries matching `eq:coarse_grained_state`
  and `eq:angles_phases`).
* `sparseGroverRudolph`: Grover–Rudolph circuit (`alg:gr`) driven by `findSparseAnglesLayer`.

## Main results

* `sparseCoarseVector_toState`: exact agreement between sparse coarse-graining and
  `coarseGrain s.toState k hk`.
* `sparseCoarseVector_sparsity_le`, `findSparseAnglesLayer_length_le`: sparsity preservation
  `d_k ≤ d` (`main.tex:243, 251`).
* `findSparseAngles_classicalOps_le`: `O(d n)` classical preprocessing complexity
  (`main.tex:246-247`).
* `sparseGroverRudolph_correct`: exact state preparation of `s.toState` up to global phase.
* `sparseGroverRudolph_toffoliCount_le`, `sparseGroverRudolph_cnotCount_le`,
  `sparseGroverRudolph_oneQubitCount_le`, `sparseGroverRudolph_length_le`: `O(d n^2)` quantum
  gate complexity (`main.tex:236, 251-253`).
-/

public section

namespace Papers.arxiv_2310_19309

open Cslib.Quantum Finset

/-! ### Sorted sparse vector representation `(λ, φ)` -/

/-- Sorted lookup in an association list of `(index, amplitude)` pairs, returning `0` if absent. -/
def lookupSorted (entries : List (ℕ × ℂ)) (idx : ℕ) : ℂ :=
  match entries.find? (fun p => p.1 == idx) with
  | some p => p.2
  | none => 0

@[simp] theorem lookupSorted_nil (idx : ℕ) : lookupSorted [] idx = 0 := by rfl

theorem lookupSorted_cons_eq (i : ℕ) (v : ℂ) (rest : List (ℕ × ℂ)) :
    lookupSorted ((i, v) :: rest) i = v := by
  simp [lookupSorted]

theorem lookupSorted_cons_ne {i idx : ℕ} (h : i ≠ idx) (v : ℂ) (rest : List (ℕ × ℂ)) :
    lookupSorted ((i, v) :: rest) idx = lookupSorted rest idx := by
  have hbeq : (i == idx) = false := beq_false_of_ne h
  simp [lookupSorted, hbeq]

theorem lookupSorted_eq_zero_of_notMem {entries : List (ℕ × ℂ)} {idx : ℕ}
    (h : idx ∉ entries.map Prod.fst) : lookupSorted entries idx = 0 := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [lookupSorted_cons_ne (Ne.symm h.1)]
    exact ih h.2

theorem lookupSorted_eq_zero_of_lt {i idx : ℕ} {v : ℂ} {rest : List (ℕ × ℂ)}
    (hinc : (((i, v) :: rest).map Prod.fst).Pairwise (· < ·)) (hlt : idx < i) :
    lookupSorted ((i, v) :: rest) idx = 0 := by
  apply lookupSorted_eq_zero_of_notMem
  rw [List.map_cons, List.pairwise_cons] at hinc
  rw [List.map_cons, List.mem_cons, not_or]
  refine ⟨by omega, fun hmem => ?_⟩
  have := hinc.1 idx hmem
  omega

theorem lookupSorted_mem {entries : List (ℕ × ℂ)}
    (hinc : (entries.map Prod.fst).Pairwise (· < ·)) {i : ℕ} {v : ℂ}
    (hmem : (i, v) ∈ entries) : lookupSorted entries i = v := by
  induction entries with
  | nil => exact (List.not_mem_nil hmem).elim
  | cons p rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hinc
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact lookupSorted_cons_eq i v rest
    · have hne : p.1 ≠ i := Nat.ne_of_lt (hinc.1 i (List.mem_map_of_mem htail))
      rw [lookupSorted_cons_ne hne]
      exact ih hinc.2 htail

/-- Sparse representation `(λ, φ)` of a vector `ψ ∈ ℂ^{2^n}` (`main.tex:238-241`):
strictly increasing nonzero locations `λ_0 < ⋯ < λ_{d-1} < 2^n` paired with nonzero amplitudes
`φ_0, …, φ_{d-1} ∈ ℂ \ {0}`. -/
@[ext]
structure SparseVector (n : ℕ) where
  /-- List of `(location, nonzero amplitude)` pairs sorted by strictly increasing location. -/
  entries : List (ℕ × ℂ)
  /-- Locations are arranged in strictly increasing order (`main.tex:241, 322`). -/
  strictlyIncreasing : (entries.map Prod.fst).Pairwise (· < ·)
  /-- Every location lies in `{0, …, 2^n - 1}`. -/
  lt_pow : ∀ p ∈ entries, p.1 < 2 ^ n
  /-- Every stored amplitude is nonzero. -/
  values_ne_zero : ∀ p ∈ entries, p.2 ≠ 0

namespace SparseVector

/-- Sparsity `d` (number of nonzero entries). -/
def sparsity {n : ℕ} (s : SparseVector n) : ℕ := s.entries.length

/-- Increasing list of nonzero locations `λ = (λ_0, …, λ_{d-1})`. -/
def locations {n : ℕ} (s : SparseVector n) : List ℕ := s.entries.map Prod.fst

/-- List of nonzero amplitudes `φ = (φ_0, …, φ_{d-1})`. -/
def values {n : ℕ} (s : SparseVector n) : List ℂ := s.entries.map Prod.snd

theorem sparsity_eq {n : ℕ} (s : SparseVector n) : s.sparsity = s.entries.length := by rfl

theorem locations_strictlyIncreasing {n : ℕ} (s : SparseVector n) :
    s.locations.Pairwise (· < ·) :=
  s.strictlyIncreasing

theorem locations_length {n : ℕ} (s : SparseVector n) : s.locations.length = s.sparsity :=
  List.length_map _

theorem locations_getElem {n : ℕ} (s : SparseVector n) {i : ℕ} (hi : i < s.sparsity) :
    s.locations[i]'(by rw [locations_length]; exact hi) =
      (s.entries[i]'(by rwa [← sparsity_eq])).1 := by
  simp [locations]

theorem mem_locations_iff {n : ℕ} (s : SparseVector n) {idx : ℕ} :
    idx ∈ s.locations ↔ ∃ p ∈ s.entries, p.1 = idx :=
  List.mem_map

/-- Dense `n`-qubit amplitude vector represented by `s`. -/
def toState {n : ℕ} (s : SparseVector n) (x : Fin n → Bool) : ℂ :=
  lookupSorted s.entries (bitsToNat x)

theorem toState_eq_zero_of_notMem {n : ℕ} (s : SparseVector n) {x : Fin n → Bool}
    (h : bitsToNat x ∉ s.locations) : s.toState x = 0 :=
  lookupSorted_eq_zero_of_notMem h

theorem toState_natToBits {n : ℕ} (s : SparseVector n) {i : ℕ} (hi : i < 2 ^ n) :
    s.toState (natToBits n i) = lookupSorted s.entries i := by
  simp [toState, bitsToNat_natToBits hi]

theorem toState_ne_zero_iff {n : ℕ} (s : SparseVector n) (x : Fin n → Bool) :
    s.toState x ≠ 0 ↔ bitsToNat x ∈ s.locations := by
  constructor
  · intro hne
    by_contra hnot
    exact hne (lookupSorted_eq_zero_of_notMem hnot)
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
    have hval : s.toState x = p.2 := by
      rw [toState, ← hpeq]
      exact lookupSorted_mem s.strictlyIncreasing hp
    rw [hval]
    exact s.values_ne_zero p hp

theorem locations_nodup {n : ℕ} (s : SparseVector n) : s.locations.Nodup :=
  s.strictlyIncreasing.imp fun h => Nat.ne_of_lt h

/-- The support cardinality of `s.toState` equals `s.sparsity`. -/
theorem card_support_eq_sparsity {n : ℕ} (s : SparseVector n) :
    (Finset.univ.filter fun x : Fin n → Bool => s.toState x ≠ 0).card = s.sparsity := by
  have hbij : (Finset.univ.filter fun x : Fin n → Bool => s.toState x ≠ 0).image bitsToNat =
      s.locations.toFinset := by
    ext idx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, toState_ne_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
      have hlt := s.lt_pow p hp
      exact ⟨natToBits n p.1, by rwa [bitsToNat_natToBits hlt], bitsToNat_natToBits hlt⟩
  rw [← Finset.card_image_of_injective _ bitsToNat_injective, hbij,
    List.toFinset_card_of_nodup s.locations_nodup, locations, List.length_map, sparsity]

/-- Sparsity is bounded by the Hilbert-space dimension `2^n`. -/
theorem sparsity_le_two_pow {n : ℕ} (s : SparseVector n) : s.sparsity ≤ 2 ^ n := by
  rw [← card_support_eq_sparsity]
  calc (Finset.univ.filter fun x : Fin n → Bool => s.toState x ≠ 0).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

/-- Any sparse vector with `sparsity > 0` defines a nonzero state in `Qubits n`. -/
theorem toState_ne_zero_of_pos {n : ℕ} (s : SparseVector n) (hd : 0 < s.sparsity) :
    WithLp.toLp 2 s.toState ≠ (0 : Qubits n) := by
  intro h0
  have hcard := s.card_support_eq_sparsity
  have hempty : (Finset.univ.filter fun x : Fin n → Bool => s.toState x ≠ 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _
    have hx := congrArg (fun ψ : Qubits n => ψ.ofLp x) h0
    simpa using hx
  rw [hempty, Finset.card_empty] at hcard
  omega

end SparseVector

/-! ### Algorithm 3 (`FindSparseAngles`): linear-time sparse coarse-graining -/

/-- One layer of Algorithm 3 (`alg:sparseAngles`, `main.tex:255-285`): given sorted nonzero
`(index, amplitude)` pairs at level `k + 1`, produces the level-`k` sorted nonzero pairs and
the layer-`k` angle dictionary `(natToBits k p, θ, φ)` in a single linear pass. -/
noncomputable def sparseCoarseStep (k : ℕ) :
    List (ℕ × ℂ) → List (ℕ × ℂ) × AngleDict k
  | [] => ([], [])
  | [(idx, v)] =>
    let p := idx / 2
    if idx % 2 = 0 then
      ([(p, v)], [(natToBits k p, (0, 0))])
    else
      ([(p, (‖v‖ : ℂ))], [(natToBits k p, (Real.pi, Complex.arg v))])
  | (idx₁, v₁) :: (idx₂, v₂) :: rest =>
    if idx₁ % 2 = 0 ∧ idx₂ = idx₁ + 1 then
      let p := idx₁ / 2
      let r := Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)
      let c := Complex.exp (Complex.I * Complex.arg v₁) * (r : ℂ)
      let θ := 2 * Real.arccos (‖v₁‖ / r)
      let φ := Complex.arg v₂ - Complex.arg v₁
      let res := sparseCoarseStep k rest
      ((p, c) :: res.1, (natToBits k p, (θ, φ)) :: res.2)
    else
      let p := idx₁ / 2
      let res := sparseCoarseStep k ((idx₂, v₂) :: rest)
      if idx₁ % 2 = 0 then
        ((p, v₁) :: res.1, (natToBits k p, (0, 0)) :: res.2)
      else
        ((p, (‖v₁‖ : ℂ)) :: res.1, (natToBits k p, (Real.pi, Complex.arg v₁)) :: res.2)

/-- Classical loop-iteration count of `sparseCoarseStep` (`main.tex:246-247, 264-280`). -/
def sparseCoarseStepOps : List (ℕ × ℂ) → ℕ
  | [] => 0
  | [_] => 1
  | (idx₁, _) :: (idx₂, v₂) :: rest =>
    if idx₁ % 2 = 0 ∧ idx₂ = idx₁ + 1 then
      1 + sparseCoarseStepOps rest
    else
      1 + sparseCoarseStepOps ((idx₂, v₂) :: rest)

theorem sparseCoarseStepOps_le (entries : List (ℕ × ℂ)) :
    sparseCoarseStepOps entries ≤ entries.length := by
  induction hlen : entries.length using Nat.strong_induction_on generalizing entries with
  | ind m ih =>
    subst hlen
    match entries with
    | [] => simp [sparseCoarseStepOps]
    | [_] => simp [sparseCoarseStepOps]
    | (idx₁, v₁) :: (idx₂, v₂) :: rest =>
      simp only [sparseCoarseStepOps]
      split_ifs
      · have h1 := ih rest.length (by simp) rest rfl
        simp; omega
      · have h1 := ih ((idx₂, v₂) :: rest).length (by simp) ((idx₂, v₂) :: rest) rfl
        simp at h1 ⊢; omega

theorem sparseCoarseStep_length_le (k : ℕ) (entries : List (ℕ × ℂ)) :
    (sparseCoarseStep k entries).1.length ≤ entries.length ∧
      (sparseCoarseStep k entries).2.length = (sparseCoarseStep k entries).1.length := by
  induction hlen : entries.length using Nat.strong_induction_on generalizing entries with
  | ind m ih =>
    subst hlen
    match entries with
    | [] => simp [sparseCoarseStep]
    | [(idx, v)] =>
      simp only [sparseCoarseStep]
      split_ifs <;> simp
    | (idx₁, v₁) :: (idx₂, v₂) :: rest =>
      simp only [sparseCoarseStep]
      split_ifs
      · have h1 := ih rest.length (by simp) rest rfl
        simp; omega
      · have h1 := ih ((idx₂, v₂) :: rest).length (by simp) ((idx₂, v₂) :: rest) rfl
        simp at h1 ⊢; omega
      · have h1 := ih ((idx₂, v₂) :: rest).length (by simp) ((idx₂, v₂) :: rest) rfl
        simp at h1 ⊢; omega

private lemma mem_sparseCoarseStep_fst_div (k : ℕ) (entries : List (ℕ × ℂ)) :
    ∀ p ∈ (sparseCoarseStep k entries).1, ∃ q ∈ entries, p.1 = q.1 / 2 := by
  induction hlen : entries.length using Nat.strong_induction_on generalizing entries with
  | ind m ih =>
    subst hlen
    match entries with
    | [] => simp [sparseCoarseStep]
    | [(idx, v)] =>
      simp only [sparseCoarseStep]
      split_ifs <;> intro p hp <;> simp only [List.mem_singleton] at hp <;> subst hp <;>
        exact ⟨(idx, v), List.mem_singleton.mpr rfl, rfl⟩
    | (idx₁, v₁) :: (idx₂, v₂) :: rest =>
      simp only [sparseCoarseStep]
      split_ifs with hpair heven
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · exact ⟨(idx₁, v₁), List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hqeq⟩ := ih rest.length (by simp) rest rfl p htail
          exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq), hqeq⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · exact ⟨(idx₁, v₁), List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hqeq⟩ :=
            ih ((idx₂, v₂) :: rest).length (by simp) ((idx₂, v₂) :: rest) rfl p htail
          exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · exact ⟨(idx₁, v₁), List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, hqeq⟩ :=
            ih ((idx₂, v₂) :: rest).length (by simp) ((idx₂, v₂) :: rest) rfl p htail
          exact ⟨q, List.mem_cons_of_mem _ hq, hqeq⟩

private lemma sparseCoarseStep_invariants (k : ℕ) (entries : List (ℕ × ℂ))
    (hinc : (entries.map Prod.fst).Pairwise (· < ·))
    (hlt : ∀ p ∈ entries, p.1 < 2 ^ (k + 1))
    (hne : ∀ p ∈ entries, p.2 ≠ 0) :
    ((sparseCoarseStep k entries).1.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ (sparseCoarseStep k entries).1, p.1 < 2 ^ k) ∧
      (∀ p ∈ (sparseCoarseStep k entries).1, p.2 ≠ 0) := by
  induction hlen : entries.length using Nat.strong_induction_on generalizing entries with
  | ind m ih =>
    match entries with
    | [] => simp [sparseCoarseStep]
    | [(idx, v)] =>
      have hidx : idx < 2 ^ (k + 1) := hlt (idx, v) List.mem_cons_self
      have hv : v ≠ 0 := hne (idx, v) List.mem_cons_self
      simp only [sparseCoarseStep]
      split_ifs
      · refine ⟨by simp, fun p hp => ?_, fun p hp => ?_⟩
        · simp only [List.mem_singleton] at hp; subst hp
          rw [pow_succ'] at hidx; omega
        · simp only [List.mem_singleton] at hp; subst hp; exact hv
      · refine ⟨by simp, fun p hp => ?_, fun p hp => ?_⟩
        · simp only [List.mem_singleton] at hp; subst hp
          rw [pow_succ'] at hidx; omega
        · simp only [List.mem_singleton] at hp; subst hp
          exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    | (idx₁, v₁) :: (idx₂, v₂) :: rest =>
      have hidx₁ : idx₁ < 2 ^ (k + 1) := hlt (idx₁, v₁) List.mem_cons_self
      have hv₁ : v₁ ≠ 0 := hne (idx₁, v₁) List.mem_cons_self
      have hv₂ : v₂ ≠ 0 := hne (idx₂, v₂) (List.mem_cons_of_mem _ List.mem_cons_self)
      have hinc1 : (∀ a ∈ (((idx₂, v₂) :: rest).map Prod.fst), idx₁ < a) ∧
          (((idx₂, v₂) :: rest).map Prod.fst).Pairwise (· < ·) := List.pairwise_cons.mp hinc
      have hinc2 := (List.pairwise_cons.mp hinc1.2)
      simp only [sparseCoarseStep]
      split_ifs with hpair heven
      · have hrest := ih rest.length (by simp at hlen ⊢; omega) rest
          hinc2.2
          (fun p hp => hlt p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
          (fun p hp => hne p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) rfl
        have hcne : Complex.exp (Complex.I * Complex.arg v₁) *
            (Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) : ℂ) ≠ 0 := by
          refine mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ?_)
          exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun q hq => ?_, hrest.1⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k rest p hp
          have hrgt : idx₂ < r.1 := hinc2.1 r.1 (List.mem_map_of_mem hr)
          omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | htail
          · rw [pow_succ'] at hidx₁; omega
          · exact hrest.2.1 p htail
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | htail
          · exact hcne
          · exact hrest.2.2 p htail
      · have htail := ih ((idx₂, v₂) :: rest).length (by simp at hlen ⊢; omega)
          ((idx₂, v₂) :: rest)
          hinc1.2
          (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
          (fun p hp => hne p (List.mem_cons_of_mem _ hp)) rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun q hq => ?_, htail.1⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k ((idx₂, v₂) :: rest) p hp
          rcases List.mem_cons.mp hr with rfl | hrmem
          · have h12 : idx₁ < idx₂ := hinc1.1 idx₂ List.mem_cons_self
            omega
          · have h12 : idx₁ < idx₂ := hinc1.1 idx₂ List.mem_cons_self
            have h2r : idx₂ < r.1 := hinc2.1 r.1 (List.mem_map_of_mem hrmem)
            omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | ht
          · rw [pow_succ'] at hidx₁; omega
          · exact htail.2.1 p ht
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | ht
          · exact hv₁
          · exact htail.2.2 p ht
      · have htail := ih ((idx₂, v₂) :: rest).length (by simp at hlen ⊢; omega)
          ((idx₂, v₂) :: rest)
          hinc1.2
          (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
          (fun p hp => hne p (List.mem_cons_of_mem _ hp)) rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun q hq => ?_, htail.1⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k ((idx₂, v₂) :: rest) p hp
          rcases List.mem_cons.mp hr with rfl | hrmem
          · have h12 : idx₁ < idx₂ := hinc1.1 idx₂ List.mem_cons_self
            omega
          · have h12 : idx₁ < idx₂ := hinc1.1 idx₂ List.mem_cons_self
            have h2r : idx₂ < r.1 := hinc2.1 r.1 (List.mem_map_of_mem hrmem)
            omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | ht
          · rw [pow_succ'] at hidx₁; omega
          · exact htail.2.1 p ht
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | ht
          · exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv₁)
          · exact htail.2.2 p ht

private lemma coarseGrainStep_single_even (v : ℂ) :
    Complex.exp (Complex.I * Complex.arg v) * (Real.sqrt (‖v‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) : ℂ) = v := by
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq (norm_nonneg v)]
  rw [mul_comm, mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I v

private lemma coarseGrainStep_single_odd (v : ℂ) :
    Complex.exp (Complex.I * Complex.arg (0 : ℂ)) *
      (Real.sqrt (‖(0 : ℂ)‖ ^ 2 + ‖v‖ ^ 2) : ℂ) = (‖v‖ : ℂ) := by
  simp [Complex.arg_zero, Real.sqrt_sq (norm_nonneg v)]

private lemma sparseCoarseStep_lookup (k : ℕ) (entries : List (ℕ × ℂ))
    (hinc : (entries.map Prod.fst).Pairwise (· < ·))
    (hlt : ∀ p ∈ entries, p.1 < 2 ^ (k + 1))
    (x : Fin k → Bool) :
    lookupSorted (sparseCoarseStep k entries).1 (bitsToNat x) =
      coarseGrainStep (fun y => lookupSorted entries (bitsToNat y)) x := by
  induction hlen : entries.length using Nat.strong_induction_on generalizing entries with
  | ind m ih =>
    have h0 : bitsToNat (Fin.snoc x false) = 2 * bitsToNat x := by simp
    have h1 : bitsToNat (Fin.snoc x true) = 2 * bitsToNat x + 1 := by simp
    match entries with
    | [] =>
      simp [sparseCoarseStep, coarseGrainStep_eq_exp_mul_sqrt]
    | [(idx, v)] =>
      simp only [sparseCoarseStep, coarseGrainStep_eq_exp_mul_sqrt, h0, h1]
      split_ifs with heven
      · by_cases hx : bitsToNat x = idx / 2
        · have heq0 : idx = 2 * (idx / 2) := by omega
          have hne1 : idx ≠ idx + 1 := by omega
          rw [hx, lookupSorted_cons_eq, ← heq0, lookupSorted_cons_eq,
            lookupSorted_cons_ne hne1, lookupSorted_nil]
          exact (coarseGrainStep_single_even v).symm
        · have hne0 : idx ≠ 2 * bitsToNat x := by omega
          have hne1 : idx ≠ 2 * bitsToNat x + 1 := by omega
          rw [lookupSorted_cons_ne (Ne.symm hx), lookupSorted_nil,
            lookupSorted_cons_ne hne0, lookupSorted_cons_ne hne1, lookupSorted_nil]
          simp
      · by_cases hx : bitsToNat x = idx / 2
        · have hne0 : idx ≠ 2 * (idx / 2) := by omega
          have heq1 : idx = 2 * (idx / 2) + 1 := by omega
          rw [hx, lookupSorted_cons_eq, lookupSorted_cons_ne hne0, lookupSorted_nil,
            ← heq1, lookupSorted_cons_eq]
          exact (coarseGrainStep_single_odd v).symm
        · have hne0 : idx ≠ 2 * bitsToNat x := by omega
          have hne1 : idx ≠ 2 * bitsToNat x + 1 := by omega
          rw [lookupSorted_cons_ne (Ne.symm hx), lookupSorted_nil,
            lookupSorted_cons_ne hne0, lookupSorted_cons_ne hne1, lookupSorted_nil]
          simp
    | (idx₁, v₁) :: (idx₂, v₂) :: rest =>
      have hinc1 : (∀ a ∈ (((idx₂, v₂) :: rest).map Prod.fst), idx₁ < a) ∧
          (((idx₂, v₂) :: rest).map Prod.fst).Pairwise (· < ·) := List.pairwise_cons.mp hinc
      have hinc2 := List.pairwise_cons.mp hinc1.2
      have h12 : idx₁ < idx₂ := hinc1.1 idx₂ List.mem_cons_self
      simp only [sparseCoarseStep]
      split_ifs with hpair heven
      · by_cases hx : bitsToNat x = idx₁ / 2
        · have heq0 : idx₁ = 2 * bitsToNat x := by omega
          have hne10 : idx₁ ≠ idx₁ + 1 := by omega
          rw [hx, lookupSorted_cons_eq, coarseGrainStep_eq_exp_mul_sqrt, h0, h1, ← heq0,
            lookupSorted_cons_eq, lookupSorted_cons_ne hne10, ← hpair.2, lookupSorted_cons_eq]
        · by_cases hlt_x : bitsToNat x < idx₁ / 2
          · have hlt0 : 2 * bitsToNat x < idx₁ := by omega
            have hlt1 : 2 * bitsToNat x + 1 < idx₁ := by omega
            have hnot : bitsToNat x ∉ (sparseCoarseStep k rest).1.map Prod.fst := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
              obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k rest p hp
              have hrgt : idx₂ < r.1 := hinc2.1 r.1 (List.mem_map_of_mem hr)
              omega
            rw [lookupSorted_cons_ne (Ne.symm hx), lookupSorted_eq_zero_of_notMem hnot,
              coarseGrainStep_eq_exp_mul_sqrt, h0, h1, lookupSorted_eq_zero_of_lt hinc hlt0,
              lookupSorted_eq_zero_of_lt hinc hlt1]
            simp
          · have hne0 : idx₁ ≠ 2 * bitsToNat x := by omega
            have hne0' : idx₂ ≠ 2 * bitsToNat x := by omega
            have hne1 : idx₁ ≠ 2 * bitsToNat x + 1 := by omega
            have hne1' : idx₂ ≠ 2 * bitsToNat x + 1 := by omega
            rw [lookupSorted_cons_ne (Ne.symm hx),
              ih rest.length (by simp at hlen ⊢; omega) rest hinc2.2
                (fun p hp => hlt p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) rfl,
              coarseGrainStep_eq_exp_mul_sqrt, coarseGrainStep_eq_exp_mul_sqrt, h0, h1,
              lookupSorted_cons_ne hne0, lookupSorted_cons_ne hne0',
              lookupSorted_cons_ne hne1, lookupSorted_cons_ne hne1']
      · by_cases hx : bitsToNat x = idx₁ / 2
        · have heq0 : idx₁ = 2 * bitsToNat x := by omega
          have hne1 : idx₁ ≠ idx₁ + 1 := by omega
          have hlt2 : idx₁ + 1 < idx₂ := by omega
          rw [hx, lookupSorted_cons_eq, coarseGrainStep_eq_exp_mul_sqrt, h0, h1, ← heq0,
            lookupSorted_cons_eq, lookupSorted_cons_ne hne1,
            lookupSorted_eq_zero_of_lt hinc1.2 hlt2]
          exact (coarseGrainStep_single_even v₁).symm
        · by_cases hlt_x : bitsToNat x < idx₁ / 2
          · have hlt0 : 2 * bitsToNat x < idx₁ := by omega
            have hlt1 : 2 * bitsToNat x + 1 < idx₁ := by omega
            have hnot : bitsToNat x ∉
                (sparseCoarseStep k ((idx₂, v₂) :: rest)).1.map Prod.fst := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
              obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k ((idx₂, v₂) :: rest) p hp
              rcases List.mem_cons.mp hr with rfl | hrmem
              · omega
              · have := hinc2.1 r.1 (List.mem_map_of_mem hrmem); omega
            rw [lookupSorted_cons_ne (Ne.symm hx), lookupSorted_eq_zero_of_notMem hnot,
              coarseGrainStep_eq_exp_mul_sqrt, h0, h1, lookupSorted_eq_zero_of_lt hinc hlt0,
              lookupSorted_eq_zero_of_lt hinc hlt1]
            simp
          · have hne0 : idx₁ ≠ 2 * bitsToNat x := by omega
            have hne1 : idx₁ ≠ 2 * bitsToNat x + 1 := by omega
            rw [lookupSorted_cons_ne (Ne.symm hx),
              ih ((idx₂, v₂) :: rest).length (by simp at hlen ⊢; omega) ((idx₂, v₂) :: rest)
                hinc1.2 (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) rfl,
              coarseGrainStep_eq_exp_mul_sqrt, coarseGrainStep_eq_exp_mul_sqrt, h0, h1,
              lookupSorted_cons_ne hne0, lookupSorted_cons_ne hne1]
      · by_cases hx : bitsToNat x = idx₁ / 2
        · have hne0 : idx₁ ≠ 2 * bitsToNat x := by omega
          have heq1 : idx₁ = 2 * bitsToNat x + 1 := by omega
          have hlt2 : 2 * bitsToNat x < idx₂ := by omega
          rw [hx, lookupSorted_cons_eq, coarseGrainStep_eq_exp_mul_sqrt, h0, h1,
            lookupSorted_cons_ne hne0, lookupSorted_eq_zero_of_lt hinc1.2 hlt2,
            ← heq1, lookupSorted_cons_eq]
          exact (coarseGrainStep_single_odd v₁).symm
        · by_cases hlt_x : bitsToNat x < idx₁ / 2
          · have hlt0 : 2 * bitsToNat x < idx₁ := by omega
            have hlt1 : 2 * bitsToNat x + 1 < idx₁ := by omega
            have hnot : bitsToNat x ∉
                (sparseCoarseStep k ((idx₂, v₂) :: rest)).1.map Prod.fst := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
              obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k ((idx₂, v₂) :: rest) p hp
              rcases List.mem_cons.mp hr with rfl | hrmem
              · omega
              · have := hinc2.1 r.1 (List.mem_map_of_mem hrmem); omega
            rw [lookupSorted_cons_ne (Ne.symm hx), lookupSorted_eq_zero_of_notMem hnot,
              coarseGrainStep_eq_exp_mul_sqrt, h0, h1, lookupSorted_eq_zero_of_lt hinc hlt0,
              lookupSorted_eq_zero_of_lt hinc hlt1]
            simp
          · have hne0 : idx₁ ≠ 2 * bitsToNat x := by omega
            have hne1 : idx₁ ≠ 2 * bitsToNat x + 1 := by omega
            rw [lookupSorted_cons_ne (Ne.symm hx),
              ih ((idx₂, v₂) :: rest).length (by simp at hlen ⊢; omega) ((idx₂, v₂) :: rest)
                hinc1.2 (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) rfl,
              coarseGrainStep_eq_exp_mul_sqrt, coarseGrainStep_eq_exp_mul_sqrt, h0, h1,
              lookupSorted_cons_ne hne0, lookupSorted_cons_ne hne1]

private lemma sparseCoarseStep_dict_keys (k : ℕ) (entries : List (ℕ × ℂ)) :
    (sparseCoarseStep k entries).2.map Prod.fst =
      ((sparseCoarseStep k entries).1.map Prod.fst).map (natToBits k) := by
  induction hlen : entries.length using Nat.strong_induction_on generalizing entries with
  | ind m ih =>
    subst hlen
    match entries with
    | [] => simp [sparseCoarseStep]
    | [(idx, v)] =>
      simp only [sparseCoarseStep]
      split_ifs <;> simp
    | (idx₁, v₁) :: (idx₂, v₂) :: rest =>
      simp only [sparseCoarseStep]
      split_ifs
      · rw [List.map_cons, List.map_cons, List.map_cons, ih rest.length (by simp) rest rfl]
      · rw [List.map_cons, List.map_cons, List.map_cons,
          ih ((idx₂, v₂) :: rest).length (by simp) ((idx₂, v₂) :: rest) rfl]
      · rw [List.map_cons, List.map_cons, List.map_cons,
          ih ((idx₂, v₂) :: rest).length (by simp) ((idx₂, v₂) :: rest) rfl]

private lemma pair_cos_eq (v₁ v₂ : ℂ) (hv₁ : v₁ ≠ 0) :
    let r := Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)
    let c := Complex.exp (Complex.I * Complex.arg v₁) * (r : ℂ)
    let θ := 2 * Real.arccos (‖v₁‖ / r)
    c * (Real.cos (θ / 2) : ℂ) = v₁ := by
  dsimp only
  set r := Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hv1_le : ‖v₁‖ ≤ r := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖v₂‖])
  have hcos : Real.cos (2 * Real.arccos (‖v₁‖ / r) / 2) = ‖v₁‖ / r := by
    rw [mul_div_cancel_left₀ _ (by norm_num)]
    exact Real.cos_arccos (by linarith [div_nonneg (norm_nonneg v₁) (le_of_lt hr_pos)])
      ((div_le_one hr_pos).mpr hv1_le)
  rw [hcos]
  have hcancel : (r : ℂ) * ((‖v₁‖ / r : ℝ) : ℂ) = (‖v₁‖ : ℂ) := by
    push_cast; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_ne)
  calc Complex.exp (Complex.I * Complex.arg v₁) * (r : ℂ) * ((‖v₁‖ / r : ℝ) : ℂ)
      = Complex.exp (Complex.I * Complex.arg v₁) * ((r : ℂ) * ((‖v₁‖ / r : ℝ) : ℂ)) := by ring
    _ = (‖v₁‖ : ℂ) * Complex.exp (Complex.arg v₁ * Complex.I) := by
        rw [hcancel, mul_comm Complex.I, mul_comm]
    _ = v₁ := Complex.norm_mul_exp_arg_mul_I v₁

private lemma pair_exp_sin_eq (v₁ v₂ : ℂ) (hv₁ : v₁ ≠ 0) :
    let r := Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)
    let c := Complex.exp (Complex.I * Complex.arg v₁) * (r : ℂ)
    let θ := 2 * Real.arccos (‖v₁‖ / r)
    let φ := Complex.arg v₂ - Complex.arg v₁
    c * (Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)) = v₂ := by
  dsimp only
  set r := Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsin : Real.sin (2 * Real.arccos (‖v₁‖ / r) / 2) = ‖v₂‖ / r := by
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.sin_arccos]
    have h1 : 1 - (‖v₁‖ / r) ^ 2 = (‖v₂‖ / r) ^ 2 := by field_simp; linarith [hr_sq]
    rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg _) (le_of_lt hr_pos))]
  rw [hsin]
  have hexp : Complex.exp (Complex.I * Complex.arg v₁) *
      Complex.exp (Complex.I * ((Complex.arg v₂ - Complex.arg v₁ : ℝ) : ℂ)) =
      Complex.exp (Complex.arg v₂ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcancel : (r : ℂ) * ((‖v₂‖ / r : ℝ) : ℂ) = (‖v₂‖ : ℂ) := by
    push_cast; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_ne)
  calc Complex.exp (Complex.I * Complex.arg v₁) * (r : ℂ) *
          (Complex.exp (Complex.I * ((Complex.arg v₂ - Complex.arg v₁ : ℝ) : ℂ)) *
            ((‖v₂‖ / r : ℝ) : ℂ))
      = (Complex.exp (Complex.I * Complex.arg v₁) *
          Complex.exp (Complex.I * ((Complex.arg v₂ - Complex.arg v₁ : ℝ) : ℂ))) *
          ((r : ℂ) * ((‖v₂‖ / r : ℝ) : ℂ)) := by ring
    _ = (‖v₂‖ : ℂ) * Complex.exp (Complex.arg v₂ * Complex.I) := by rw [hexp, hcancel, mul_comm]
    _ = v₂ := Complex.norm_mul_exp_arg_mul_I v₂

private lemma sparseCoarseStep_dict_valid (k : ℕ) (entries : List (ℕ × ℂ))
    (hinc : (entries.map Prod.fst).Pairwise (· < ·))
    (hlt : ∀ p ∈ entries, p.1 < 2 ^ (k + 1))
    (hne : ∀ p ∈ entries, p.2 ≠ 0) :
    ((sparseCoarseStep k entries).2.map Prod.fst).Nodup ∧
      ∀ x : Fin k → Bool,
        lookupSorted (sparseCoarseStep k entries).1 (bitsToNat x) ≠ 0 →
        ∃ θ φ : ℝ, (x, (θ, φ)) ∈ (sparseCoarseStep k entries).2 ∧
          lookupSorted (sparseCoarseStep k entries).1 (bitsToNat x) * (Real.cos (θ / 2) : ℂ) =
            lookupSorted entries (bitsToNat (Fin.snoc x false)) ∧
          lookupSorted (sparseCoarseStep k entries).1 (bitsToNat x) *
              (Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)) =
            lookupSorted entries (bitsToNat (Fin.snoc x true)) := by
  have hinv := sparseCoarseStep_invariants k entries hinc hlt hne
  refine ⟨?_, ?_⟩
  · rw [sparseCoarseStep_dict_keys,
      List.nodup_map_iff_inj_on (hinv.1.imp fun h => Nat.ne_of_lt h)]
    intro a ha b hb hab
    rcases List.mem_map.mp ha with ⟨pa, hpa, rfl⟩
    rcases List.mem_map.mp hb with ⟨pb, hpb, rfl⟩
    have := congrArg bitsToNat hab
    rwa [bitsToNat_natToBits (hinv.2.1 pa hpa), bitsToNat_natToBits (hinv.2.1 pb hpb)] at this
  · intro x hx
    induction hlen : entries.length using Nat.strong_induction_on generalizing entries with
    | ind m ih =>
      have h0 : bitsToNat (Fin.snoc x false) = 2 * bitsToNat x := by simp
      have h1 : bitsToNat (Fin.snoc x true) = 2 * bitsToNat x + 1 := by simp
      match entries with
      | [] => simp [sparseCoarseStep] at hx
      | [(idx, v)] =>
        have hidx : idx < 2 ^ (k + 1) := hlt (idx, v) List.mem_cons_self
        have hdiv_lt : idx / 2 < 2 ^ k := by rw [pow_succ'] at hidx; omega
        simp only [sparseCoarseStep] at hx ⊢
        split_ifs at hx ⊢ with heven
        · have hx_eq : bitsToNat x = idx / 2 := by
            by_contra hne_x
            rw [lookupSorted_cons_ne (Ne.symm hne_x), lookupSorted_nil] at hx
            exact hx rfl
          have hxbits : natToBits k (idx / 2) = x := by rw [← hx_eq, natToBits_bitsToNat]
          refine ⟨0, 0, by simp [hxbits], ?_, ?_⟩
          · rw [h0, hx_eq, lookupSorted_cons_eq, show 2 * (idx / 2) = idx by omega,
              lookupSorted_cons_eq]
            simp
          · rw [h1, hx_eq, lookupSorted_cons_eq, lookupSorted_cons_ne (by omega), lookupSorted_nil]
            simp
        · have hx_eq : bitsToNat x = idx / 2 := by
            by_contra hne_x
            rw [lookupSorted_cons_ne (Ne.symm hne_x), lookupSorted_nil] at hx
            exact hx rfl
          have hxbits : natToBits k (idx / 2) = x := by rw [← hx_eq, natToBits_bitsToNat]
          refine ⟨Real.pi, Complex.arg v, by simp [hxbits], ?_, ?_⟩
          · rw [h0, hx_eq, lookupSorted_cons_eq, lookupSorted_cons_ne (by omega), lookupSorted_nil]
            simp [Real.cos_pi_div_two]
          · rw [h1, hx_eq, lookupSorted_cons_eq, show 2 * (idx / 2) + 1 = idx by omega,
              lookupSorted_cons_eq]
            simp only [Real.sin_pi_div_two, Complex.ofReal_one, mul_one, mul_comm Complex.I]
            exact Complex.norm_mul_exp_arg_mul_I v
      | (idx₁, v₁) :: (idx₂, v₂) :: rest =>
        have hinc1 : (∀ a ∈ (((idx₂, v₂) :: rest).map Prod.fst), idx₁ < a) ∧
          (((idx₂, v₂) :: rest).map Prod.fst).Pairwise (· < ·) := List.pairwise_cons.mp hinc
        have hinc2 := List.pairwise_cons.mp hinc1.2
        have hv₁ : v₁ ≠ 0 := hne (idx₁, v₁) List.mem_cons_self
        have h12 : idx₁ < idx₂ := hinc1.1 idx₂ List.mem_cons_self
        have hidx₁ : idx₁ < 2 ^ (k + 1) := hlt (idx₁, v₁) List.mem_cons_self
        simp only [sparseCoarseStep] at hx ⊢
        split_ifs at hx ⊢ with hpair heven
        · by_cases hxeq : bitsToNat x = idx₁ / 2
          · have hxbits : natToBits k (idx₁ / 2) = x := by rw [← hxeq, natToBits_bitsToNat]
            refine ⟨2 * Real.arccos (‖v₁‖ / Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)),
              Complex.arg v₂ - Complex.arg v₁, by simp [hxbits], ?_, ?_⟩
            · rw [h0, hxeq, lookupSorted_cons_eq, show 2 * (idx₁ / 2) = idx₁ by omega,
                lookupSorted_cons_eq]
              exact pair_cos_eq v₁ v₂ hv₁
            · rw [h1, hxeq, lookupSorted_cons_eq, lookupSorted_cons_ne (by omega),
                show 2 * (idx₁ / 2) + 1 = idx₂ by omega, lookupSorted_cons_eq]
              exact pair_exp_sin_eq v₁ v₂ hv₁
          · rw [lookupSorted_cons_ne (Ne.symm hxeq)] at hx ⊢
            have hrest_inv := sparseCoarseStep_invariants k rest hinc2.2
              (fun p hp => hlt p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
              (fun p hp => hne p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
            obtain ⟨θ, φ, hmem, hc0, hc1⟩ := ih rest.length (by simp at hlen ⊢; omega) rest
              hinc2.2 (fun p hp => hlt p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
              (fun p hp => hne p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
              hrest_inv hx rfl
            have hgt : idx₁ / 2 < bitsToNat x := by
              by_contra hle
              have hnot : bitsToNat x ∉ (sparseCoarseStep k rest).1.map Prod.fst := by
                intro hm
                rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
                obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k rest p hp
                have := hinc2.1 r.1 (List.mem_map_of_mem hr); omega
              exact hx (lookupSorted_eq_zero_of_notMem hnot)
            refine ⟨θ, φ, List.mem_cons_of_mem _ hmem, ?_, ?_⟩
            · rw [h0, lookupSorted_cons_ne (by omega), lookupSorted_cons_ne (by omega)]
              simpa [h0] using hc0
            · rw [h1, lookupSorted_cons_ne (by omega), lookupSorted_cons_ne (by omega)]
              simpa [h1] using hc1
        · by_cases hxeq : bitsToNat x = idx₁ / 2
          · have hxbits : natToBits k (idx₁ / 2) = x := by rw [← hxeq, natToBits_bitsToNat]
            refine ⟨0, 0, by simp [hxbits], ?_, ?_⟩
            · rw [h0, hxeq, lookupSorted_cons_eq, show 2 * (idx₁ / 2) = idx₁ by omega,
                lookupSorted_cons_eq]
              simp
            · rw [h1, hxeq, lookupSorted_cons_eq, lookupSorted_cons_ne (by omega),
                lookupSorted_eq_zero_of_lt hinc1.2 (by omega)]
              simp
          · rw [lookupSorted_cons_ne (Ne.symm hxeq)] at hx ⊢
            have htail_inv := sparseCoarseStep_invariants k ((idx₂, v₂) :: rest) hinc1.2
              (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
              (fun p hp => hne p (List.mem_cons_of_mem _ hp))
            obtain ⟨θ, φ, hmem, hc0, hc1⟩ := ih ((idx₂, v₂) :: rest).length
              (by simp at hlen ⊢; omega) ((idx₂, v₂) :: rest) hinc1.2
              (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
              (fun p hp => hne p (List.mem_cons_of_mem _ hp)) htail_inv hx rfl
            have hgt : idx₁ / 2 < bitsToNat x := by
              by_contra hle
              have hnot : bitsToNat x ∉
                  (sparseCoarseStep k ((idx₂, v₂) :: rest)).1.map Prod.fst := by
                intro hm
                rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
                obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k ((idx₂, v₂) :: rest) p hp
                rcases List.mem_cons.mp hr with rfl | hrmem
                · omega
                · have := hinc2.1 r.1 (List.mem_map_of_mem hrmem); omega
              exact hx (lookupSorted_eq_zero_of_notMem hnot)
            refine ⟨θ, φ, List.mem_cons_of_mem _ hmem, ?_, ?_⟩
            · rw [h0, lookupSorted_cons_ne (by omega)]; simpa [h0] using hc0
            · rw [h1, lookupSorted_cons_ne (by omega)]; simpa [h1] using hc1
        · by_cases hxeq : bitsToNat x = idx₁ / 2
          · have hxbits : natToBits k (idx₁ / 2) = x := by rw [← hxeq, natToBits_bitsToNat]
            refine ⟨Real.pi, Complex.arg v₁, by simp [hxbits], ?_, ?_⟩
            · rw [h0, hxeq, lookupSorted_cons_eq, lookupSorted_cons_ne (by omega),
                lookupSorted_eq_zero_of_lt hinc1.2 (by omega)]
              simp [Real.cos_pi_div_two]
            · rw [h1, hxeq, lookupSorted_cons_eq, show 2 * (idx₁ / 2) + 1 = idx₁ by omega,
                lookupSorted_cons_eq]
              simp only [Real.sin_pi_div_two, Complex.ofReal_one, mul_one, mul_comm Complex.I]
              exact Complex.norm_mul_exp_arg_mul_I v₁
          · rw [lookupSorted_cons_ne (Ne.symm hxeq)] at hx ⊢
            have htail_inv := sparseCoarseStep_invariants k ((idx₂, v₂) :: rest) hinc1.2
              (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
              (fun p hp => hne p (List.mem_cons_of_mem _ hp))
            obtain ⟨θ, φ, hmem, hc0, hc1⟩ := ih ((idx₂, v₂) :: rest).length
              (by simp at hlen ⊢; omega) ((idx₂, v₂) :: rest) hinc1.2
              (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
              (fun p hp => hne p (List.mem_cons_of_mem _ hp)) htail_inv hx rfl
            have hgt : idx₁ / 2 < bitsToNat x := by
              by_contra hle
              have hnot : bitsToNat x ∉
                  (sparseCoarseStep k ((idx₂, v₂) :: rest)).1.map Prod.fst := by
                intro hm
                rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
                obtain ⟨r, hr, hreq⟩ := mem_sparseCoarseStep_fst_div k ((idx₂, v₂) :: rest) p hp
                rcases List.mem_cons.mp hr with rfl | hrmem
                · omega
                · have := hinc2.1 r.1 (List.mem_map_of_mem hrmem); omega
              exact hx (lookupSorted_eq_zero_of_notMem hnot)
            refine ⟨θ, φ, List.mem_cons_of_mem _ hmem, ?_, ?_⟩
            · rw [h0, lookupSorted_cons_ne (by omega)]; simpa [h0] using hc0
            · rw [h1, lookupSorted_cons_ne (by omega)]; simpa [h1] using hc1

/-- Recursive level-`k` sparse coarse-grained vector `(λ^{(k)}, φ^{(k)})` (`k ≤ n`) produced by
Algorithm 3 (`alg:sparseAngles`, `main.tex:255-285`). -/
noncomputable def sparseCoarseVector {n : ℕ} (s : SparseVector n) :
    ∀ (k : ℕ), k ≤ n → SparseVector k
  | k, hk =>
    if h : k = n then
      h ▸ s
    else
      let next := sparseCoarseVector s (k + 1) (by omega)
      let inv := sparseCoarseStep_invariants k next.entries next.strictlyIncreasing
        next.lt_pow next.values_ne_zero
      ⟨(sparseCoarseStep k next.entries).1, inv.1, inv.2.1, inv.2.2⟩
termination_by k _ => n - k

theorem sparseCoarseVector_self {n : ℕ} (s : SparseVector n) :
    sparseCoarseVector s n le_rfl = s := by
  rw [sparseCoarseVector, dite_eq_left rfl]

theorem sparseCoarseVector_lt_entries {n k : ℕ} (s : SparseVector n) (hk : k < n) :
    (sparseCoarseVector s k (Nat.le_of_lt hk)).entries =
      (sparseCoarseStep k (sparseCoarseVector s (k + 1) hk).entries).1 := by
  rw [sparseCoarseVector, dite_eq_right (Nat.ne_of_lt hk)]

/-- Exact semantic agreement between sparse coarse-graining and `coarseGrain s.toState k hk`. -/
theorem sparseCoarseVector_toState {n : ℕ} (s : SparseVector n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (sparseCoarseVector s k hk).toState = coarseGrain s.toState k hk := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    rw [sparseCoarseVector_self, coarseGrain_self]
  | succ d ih =>
    have hlt : k < n := by omega
    funext x
    rw [SparseVector.toState, sparseCoarseVector_lt_entries s hlt,
      sparseCoarseStep_lookup k _ (sparseCoarseVector s (k + 1) hlt).strictlyIncreasing
        (sparseCoarseVector s (k + 1) hlt).lt_pow x,
      coarseGrain_lt s.toState hlt]
    congr 1
    exact ih (k + 1) hlt (by omega)

/-- Sparsity monotonicity (`main.tex:243`): every sparse coarse-grained vector has
`d_k ≤ d = s.sparsity`. -/
theorem sparseCoarseVector_sparsity_le {n : ℕ} (s : SparseVector n) :
    ∀ (k : ℕ) (hk : k ≤ n), (sparseCoarseVector s k hk).sparsity ≤ s.sparsity := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    rw [sparseCoarseVector_self]
  | succ d ih =>
    have hlt : k < n := by omega
    rw [SparseVector.sparsity, sparseCoarseVector_lt_entries s hlt]
    exact (sparseCoarseStep_length_le k _).1.trans (ih (k + 1) hlt (by omega))

/-- Layer-`k` angle dictionary `L_k` returned by `FindSparseAngles` (`alg:sparseAngles`). -/
noncomputable def findSparseAnglesLayer {n : ℕ} (s : SparseVector n) (k : ℕ) (hk : k < n) :
    AngleDict k :=
  (sparseCoarseStep k (sparseCoarseVector s (k + 1) hk).entries).2

theorem findSparseAnglesLayer_length_le {n : ℕ} (s : SparseVector n) (k : ℕ) (hk : k < n) :
    (findSparseAnglesLayer s k hk).length ≤ s.sparsity := by
  rw [findSparseAnglesLayer, (sparseCoarseStep_length_le k _).2]
  exact (sparseCoarseStep_length_le k _).1.trans (sparseCoarseVector_sparsity_le s (k + 1) hk)

theorem findSparseAnglesLayer_valid {n : ℕ} (s : SparseVector n) (k : ℕ) (hk : k < n) :
    ValidAngleDict s.toState hk (findSparseAnglesLayer s k hk) := by
  let hnext := sparseCoarseVector s (k + 1) hk
  have hv := sparseCoarseStep_dict_valid k hnext.entries hnext.strictlyIncreasing
    hnext.lt_pow hnext.values_ne_zero
  have hst_k : ∀ x, coarseGrain s.toState k (Nat.le_of_lt hk) x =
      lookupSorted (sparseCoarseStep k hnext.entries).1 (bitsToNat x) := fun x => by
    rw [← sparseCoarseVector_toState s k (Nat.le_of_lt hk), SparseVector.toState,
      sparseCoarseVector_lt_entries s hk]
  have hst_next : ∀ y, coarseGrain s.toState (k + 1) hk y =
      lookupSorted hnext.entries (bitsToNat y) := fun y => by
    rw [← sparseCoarseVector_toState s (k + 1) hk]; rfl
  refine ValidAngleDict.intro hv.1 (fun x hx => ?_)
  rw [hst_k x] at hx
  obtain ⟨θ, φ, hmem, h0, h1⟩ := hv.2 x hx
  refine ⟨θ, φ, hmem, ?_, ?_⟩
  · rw [hst_k x, hst_next]; exact h0
  · rw [hst_k x, hst_next]; exact h1

/-- Classical complexity of `FindSparseAngles` (`main.tex:246-247`): summing the loop steps
across all layers `k = 0, …, n - 1` uses at most `s.sparsity * n` operations (`O(d n)`). -/
theorem findSparseAngles_classicalOps_le {n : ℕ} (s : SparseVector n) :
    (∑ k ∈ Finset.range n,
      if hk : k < n then sparseCoarseStepOps (sparseCoarseVector s (k + 1) hk).entries else 0) ≤
      s.sparsity * n := by
  calc ∑ k ∈ Finset.range n,
        (if hk : k < n then sparseCoarseStepOps (sparseCoarseVector s (k + 1) hk).entries else 0)
      ≤ ∑ _k ∈ Finset.range n, s.sparsity := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hlt : k < n := Finset.mem_range.mp hk
        rw [dite_eq_left hlt]
        exact (sparseCoarseStepOps_le _).trans (sparseCoarseVector_sparsity_le s (k + 1) hlt)
    _ = s.sparsity * n := by simp [mul_comm]

/-! ### Sparse Grover–Rudolph circuit: correctness and `O(d n^2)` gate complexity -/

/-- Sparse Grover–Rudolph circuit: Algorithm 1 (`alg:gr`) driven by Algorithm 3
(`alg:sparseAngles`, `main.tex:248-253`). -/
noncomputable def sparseGroverRudolph {n : ℕ} (s : SparseVector n) : Circuit (grWires n) :=
  groverRudolphCircuit n (fun k hk => findSparseAnglesLayer s k hk)

theorem sparseGroverRudolph_isOver {n : ℕ} (s : SparseVector n) :
    (sparseGroverRudolph s).IsOver ElementaryGateSet :=
  groverRudolphCircuit_isOver n _

/-- **Correctness of Sparse Grover–Rudolph (`sec:sparse-gr`, `main.tex:248-253`)**:
for any nonempty sparse vector `s`, `sparseGroverRudolph s` prepares `s.toState` up to
normalization and global phase on the `n` data qubits with all `n - 1` ancillas restored to
`|0⟩`. -/
theorem sparseGroverRudolph_correct {n : ℕ} (s : SparseVector n) (hd : 0 < s.sparsity) :
    let θ₀ : ℝ := -Complex.arg (coarseGrain s.toState 0 (Nat.zero_le n) Fin.elim0)
    (sparseGroverRudolph s).eval (ket (fun _ => false)) =
      embedState (grDataEmb n) (fun _ => false)
        ((Complex.exp (Complex.I * θ₀) / (‖(WithLp.toLp 2 s.toState : Qubits n)‖ : ℂ)) •
          WithLp.toLp 2 s.toState) :=
  groverRudolphCircuit_eval_zero (s.toState_ne_zero_of_pos hd) _
    (fun k hk => findSparseAnglesLayer_valid s k hk)

private lemma sum_range_two_mul_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (if k ≤ 1 then 0 else 2 * (k - 1)) ≤ n ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : (if m ≤ 1 then 0 else 2 * (m - 1)) ≤ 2 * m := by split_ifs <;> omega
    nlinarith

/-- Toffoli gate count of Sparse Grover–Rudolph is `≤ d * n^2` (`O(d n^2)`, `main.tex:251-252`). -/
theorem sparseGroverRudolph_toffoliCount_le {n : ℕ} (s : SparseVector n) :
    toffoliCount (sparseGroverRudolph s) ≤ s.sparsity * n ^ 2 := by
  rw [sparseGroverRudolph, groverRudolphCircuit_toffoliCount_eq_sum]
  calc ∑ k ∈ Finset.range n,
        (if hk : k < n then toffoliCount (grLayerCircuit n k hk (findSparseAnglesLayer s k hk))
          else 0)
      ≤ ∑ k ∈ Finset.range n, s.sparsity * (if k ≤ 1 then 0 else 2 * (k - 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hlt : k < n := Finset.mem_range.mp hk
        rw [dite_eq_left hlt, grLayerCircuit_toffoliCount]
        exact Nat.mul_le_mul_right _ (findSparseAnglesLayer_length_le s k hlt)
    _ = s.sparsity * ∑ k ∈ Finset.range n, (if k ≤ 1 then 0 else 2 * (k - 1)) :=
        (Finset.mul_sum ..).symm
    _ ≤ s.sparsity * n ^ 2 := Nat.mul_le_mul_left _ (sum_range_two_mul_le n)

/-- CNOT gate count of Sparse Grover–Rudolph is `≤ 2 * d * n` (`O(d n)`). -/
theorem sparseGroverRudolph_cnotCount_le {n : ℕ} (s : SparseVector n) :
    cnotCount (sparseGroverRudolph s) ≤ 2 * s.sparsity * n := by
  rw [sparseGroverRudolph, groverRudolphCircuit_cnotCount_eq_sum]
  calc ∑ k ∈ Finset.range n,
        (if hk : k < n then cnotCount (grLayerCircuit n k hk (findSparseAnglesLayer s k hk))
          else 0)
      ≤ ∑ _k ∈ Finset.range n, 2 * s.sparsity := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hlt : k < n := Finset.mem_range.mp hk
        rw [dite_eq_left hlt, grLayerCircuit_cnotCount]
        have h1 := findSparseAnglesLayer_length_le s k hlt
        have h2 : (if k = 0 then 0 else 2) ≤ 2 := by split_ifs <;> omega
        nlinarith
    _ = 2 * s.sparsity * n := by simp [mul_comm]

/-- **Main Sparse Grover–Rudolph complexity theorem (`sec:sparse-gr`, `main.tex:236, 251-253`)**:
the total elementary gate count of `sparseGroverRudolph s` scales linearly in the sparsity `d`
and quadratically in the number of qubits `n`:
`(sparseGroverRudolph s).length ≤ s.sparsity * (2 * n^2 + 6 * n)` (`O(d n^2)`). -/
theorem sparseGroverRudolph_length_le {n : ℕ} (s : SparseVector n) :
    (sparseGroverRudolph s).length ≤ s.sparsity * (2 * n ^ 2 + 6 * n) := by
  rw [sparseGroverRudolph, groverRudolphCircuit_length_eq_sum]
  have hstep : ∑ k ∈ Finset.range n,
      (if hk : k < n then (grLayerCircuit n k hk (findSparseAnglesLayer s k hk)).length else 0) ≤
      ∑ k ∈ Finset.range n, s.sparsity * (4 * k + 6) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hlt : k < n := Finset.mem_range.mp hk
    rw [dite_eq_left hlt]
    exact (grLayerCircuit_length_le n k hlt _).trans
      (Nat.mul_le_mul_right _ (findSparseAnglesLayer_length_le s k hlt))
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, (4 * k + 6) ≤ 2 * m ^ 2 + 6 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      nlinarith
  calc _ ≤ ∑ k ∈ Finset.range n, s.sparsity * (4 * k + 6) := hstep
    _ = s.sparsity * ∑ k ∈ Finset.range n, (4 * k + 6) := (Finset.mul_sum ..).symm
    _ ≤ s.sparsity * (2 * n ^ 2 + 6 * n) := Nat.mul_le_mul_left _ (hsum n)

end Papers.arxiv_2310_19309
