module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.Automata.LTLToNBW
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Deterministic Parity Automata and Safra–Piterman Trees

Defines finite deterministic min-parity word automata (`DPW`), their flat executable encoding
(`RawDPW`, `encRawDPW`), mixed-radix digit packing, and the compact `N`-node Safra–Piterman tree
determinization (`nbwToDPW`) together with its structural invariants.

## Main definitions

* `Papers.arxiv_2307_05076.DPW`: finite deterministic min-parity word automaton.
* `Papers.arxiv_2307_05076.RawDPW`: flat executable DPW encoding.
* `Papers.arxiv_2307_05076.PitermanTree`: compact `N`-node Safra–Piterman tree state.
* `Papers.arxiv_2307_05076.nbwToDPW`: Piterman NBW-to-DPW determinization.

## Main results

* `Papers.arxiv_2307_05076.DPW.not_accepts_iff`: min-parity acceptance complementation.
* `Papers.arxiv_2307_05076.unpackPiterman_packPiterman`: round-trip mixed-radix packing.
* `Papers.arxiv_2307_05076.isAncFn_pitLoc2_iff`: top-down disjointification characterization.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Deterministic Min-Parity Word Automata (`DPW`) -/

/-- A finite deterministic min-parity word automaton over alphabet `Fin A`. -/
@[ext]
structure DPW (A : ℕ) where
  /-- Number of states. -/
  numStates : ℕ
  /-- Initial state. -/
  init : Fin numStates
  /-- Deterministic transition function. -/
  step : Fin numStates → Fin A → Fin numStates
  /-- Min-parity priority assigned to each state. -/
  prio : Fin numStates → ℕ

/-- Deterministic run of a `DPW` on an infinite word `w : ℕ → Fin A`. -/
@[expose] def DPW.run {A : ℕ} (D : DPW A) (w : ℕ → Fin A) : ℕ → Fin D.numStates
  | 0 => D.init
  | t + 1 => D.step (D.run w t) (w t)

@[simp] theorem DPW.run_zero {A : ℕ} (D : DPW A) (w : ℕ → Fin A) :
    D.run w 0 = D.init := rfl

@[simp] theorem DPW.run_succ {A : ℕ} (D : DPW A) (w : ℕ → Fin A) (t : ℕ) :
    D.run w (t + 1) = D.step (D.run w t) (w t) := rfl

/-- Min-parity acceptance: the smallest priority occurring infinitely often is even. -/
@[expose] def DPW.Accepts {A : ℕ} (D : DPW A) (w : ℕ → Fin A) : Prop :=
  ∃ e : ℕ, Even e ∧
    (∀ t, ∃ t' ≥ t, D.prio (D.run w t') = e) ∧
    (∃ T, ∀ t ≥ T, e ≤ D.prio (D.run w t))

theorem DPW.accepts_iff {A : ℕ} (D : DPW A) (w : ℕ → Fin A) :
    D.Accepts w ↔
      ∃ e : ℕ, Even e ∧
        (∀ t, ∃ t' ≥ t, D.prio (D.run w t') = e) ∧
        (∃ T, ∀ t ≥ T, e ≤ D.prio (D.run w t)) := Iff.rfl

/-- Every bounded `ℕ`-valued sequence has a minimum value occurring infinitely often. -/
theorem exists_minInf_of_bdd (f : ℕ → ℕ) (B : ℕ) (hbdd : ∀ t, f t ≤ B) :
    ∃ m ≤ B, (∀ t, ∃ t' ≥ t, f t' = m) ∧ (∃ T, ∀ t ≥ T, m ≤ f t) := by
  classical
  have hExInf : ∃ m, ∀ t, ∃ t' ≥ t, f t' = m := by
    by_contra hno
    push Not at hno
    have hfin : ∀ k ≤ B, ∃ T, ∀ t ≥ T, f t ≠ k := fun k _ => hno k
    choose T hT using hfin
    let Tmax := (Finset.range (B + 1)).sup (fun k => if h : k ≤ B then T k h else 0)
    have hle : f Tmax ≤ B := hbdd Tmax
    have hTle : T (f Tmax) hle ≤ Tmax := by
      have hmem : f Tmax ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
      have := Finset.le_sup (f := fun k => if h : k ≤ B then T k h else 0) hmem
      simpa [hle] using this
    exact hT (f Tmax) hle Tmax hTle rfl
  let m := Nat.find hExInf
  have hmInf : ∀ t, ∃ t' ≥ t, f t' = m := Nat.find_spec hExInf
  have hmLe : m ≤ B := by
    obtain ⟨t', _, ht'⟩ := hmInf 0
    rw [← ht']; exact hbdd t'
  have hbelow : ∀ k < m, ∃ T, ∀ t ≥ T, f t ≠ k := by
    intro k hk
    have hnot : ¬ ∀ t, ∃ t' ≥ t, f t' = k := Nat.find_min hExInf hk
    push Not at hnot
    exact hnot
  choose Tb hTb using hbelow
  let T0 := (Finset.range m).sup (fun k => if h : k < m then Tb k h else 0)
  refine ⟨m, hmLe, hmInf, T0, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : f t ∈ Finset.range m := Finset.mem_range.mpr hlt
  have hleT : Tb (f t) hlt ≤ T0 := by
    have := Finset.le_sup (f := fun k => if h : k < m then Tb k h else 0) hmem
    simpa [hlt] using this
  exact hTb (f t) hlt t (hleT.trans ht) rfl

/-- Uniqueness of the minimum infinitely-often value of a sequence. -/
theorem minInf_unique {f : ℕ → ℕ} {m₁ m₂ : ℕ}
    (h1i : ∀ t, ∃ t' ≥ t, f t' = m₁) (h1b : ∃ T, ∀ t ≥ T, m₁ ≤ f t)
    (h2i : ∀ t, ∃ t' ≥ t, f t' = m₂) (h2b : ∃ T, ∀ t ≥ T, m₂ ≤ f t) :
    m₁ = m₂ := by
  obtain ⟨T₁, hT₁⟩ := h1b
  obtain ⟨T₂, hT₂⟩ := h2b
  obtain ⟨t₂, ht₂, hf₂⟩ := h2i T₁
  obtain ⟨t₁, ht₁, hf₁⟩ := h1i T₂
  have hle1 : m₁ ≤ m₂ := hf₂ ▸ hT₁ t₂ ht₂
  have hle2 : m₂ ≤ m₁ := hf₁ ▸ hT₂ t₁ ht₁
  omega

/-- Every `DPW` has bounded priorities along any run. -/
theorem DPW.prio_bdd {A : ℕ} (D : DPW A) :
    ∃ B, ∀ q : Fin D.numStates, D.prio q ≤ B := by
  refine ⟨(Finset.univ : Finset (Fin D.numStates)).sup D.prio, fun q => ?_⟩
  exact Finset.le_sup (f := D.prio) (Finset.mem_univ q)

/-- Min-parity rejection is equivalent to the minimum infinitely-often priority being odd. -/
theorem DPW.not_accepts_iff {A : ℕ} (D : DPW A) (w : ℕ → Fin A) :
    ¬ D.Accepts w ↔
      ∃ o : ℕ, Odd o ∧
        (∀ t, ∃ t' ≥ t, D.prio (D.run w t') = o) ∧
        (∃ T, ∀ t ≥ T, o ≤ D.prio (D.run w t)) := by
  constructor
  · intro hnot
    obtain ⟨B, hB⟩ := D.prio_bdd
    obtain ⟨m, _, hinf, hbdd⟩ := exists_minInf_of_bdd (fun t => D.prio (D.run w t)) B
      (fun t => hB _)
    rcases Nat.even_or_odd m with hev | hodd
    · exact (hnot ⟨m, hev, hinf, hbdd⟩).elim
    · exact ⟨m, hodd, hinf, hbdd⟩
  · rintro ⟨o, hodd, hoinf, hobdd⟩ ⟨e, hev, heinf, hebdd⟩
    have heq : o = e := minInf_unique hoinf hobdd heinf hebdd
    subst heq
    exact (Nat.not_even_iff_odd.mpr hodd) hev

/-! ### Executable Flat Representation (`RawDPW`) -/

/-- Flat executable representation of a `DPW` with unary-encoded state indices and priorities. -/
@[ext]
structure RawDPW where
  /-- Number of states. -/
  numStates : ℕ
  /-- Initial state index. -/
  init : ℕ
  /-- Transition table `step[q][a] = q'`. -/
  step : List (List ℕ)
  /-- Priority table `prio[q]`. -/
  prio : List ℕ
  deriving DecidableEq

/-- Tuple representation of `RawDPW` for `encPair`/`encList` encoding. -/
@[expose] def RawDPW.toRep (R : RawDPW) : ℕ × ℕ × List (List ℕ) × List ℕ :=
  (R.numStates, R.init, R.step, R.prio)

theorem RawDPW.toRep_eq (R : RawDPW) : R.toRep = (R.numStates, R.init, R.step, R.prio) := rfl

/-- Inverse of `RawDPW.toRep`. -/
@[expose] def RawDPW.ofRep (p : ℕ × ℕ × List (List ℕ) × List ℕ) : RawDPW :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- Binary encoding of tuple representation of `RawDPW`. -/
abbrev RawDPW.encRep : (ℕ × ℕ × List (List ℕ) × List ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList (encList encUnary)) (encList encUnary)))

/-- Binary encoding of `RawDPW`. -/
@[expose] def encRawDPW : RawDPW ↪ List Bool where
  toFun R := RawDPW.encRep R.toRep
  inj' R₁ R₂ h := by
    have hrep : R₁.toRep = R₂.toRep := RawDPW.encRep.injective h
    cases R₁; cases R₂; simp only [RawDPW.toRep, Prod.mk.injEq] at hrep
    rcases hrep with ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem computableInPolyTime_rawDPW_ofRep {α : Type} {encIn : α ↪ List Bool}
    {f : α → RawDPW}
    (hf : ComputableInPolyTime (fun x => (f x).toRep) encIn RawDPW.encRep) :
    ComputableInPolyTime f encIn encRawDPW := by
  have hof : ComputableInPolyTime RawDPW.ofRep RawDPW.encRep encRawDPW :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact hof.comp hf

theorem computableInPolyTime_rawDPW_toRep :
    ComputableInPolyTime RawDPW.toRep encRawDPW RawDPW.encRep :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Interpret a `RawDPW` with `0 < R.numStates` as a `DPW A`. -/
@[expose] def RawDPW.toDPW (A : ℕ) (R : RawDPW) (hpos : 0 < R.numStates) : DPW A where
  numStates := R.numStates
  init := ⟨R.init % R.numStates, Nat.mod_lt _ hpos⟩
  step q a := ⟨((R.step.getD q.val []).getD a.val 0) % R.numStates, Nat.mod_lt _ hpos⟩
  prio q := R.prio.getD q.val 0

/-! ### Mixed-Radix Packing (`packDigits` / `unpackDigits`) -/

/-- Little-endian base-`B` packing of a digit list. -/
@[expose] def packDigits (B : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldr (fun d acc => d + B * acc) 0

/-- Budget-clamped little-endian base-`B` packing of a digit list. -/
@[expose] def packDigitsBounded (B M : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldr (fun d acc => min (d + B * acc) M) 0

theorem packDigitsBounded_eq_foldr (B M : ℕ) (ds : List ℕ) :
    packDigitsBounded B M ds = ds.foldr (fun d acc => min (d + B * acc) M) 0 := rfl

/-- Extract `m` little-endian base-`B` digits from `x`. -/
@[expose] def unpackDigits (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, x => (x % B) :: unpackDigits B m (x / B)

theorem unpackDigits_zero (B x : ℕ) : unpackDigits B 0 x = [] := rfl

theorem unpackDigits_succ (B m x : ℕ) :
    unpackDigits B (m + 1) x = (x % B) :: unpackDigits B m (x / B) := rfl

@[simp] theorem packDigits_nil (B : ℕ) : packDigits B [] = 0 := rfl

@[simp] theorem packDigits_cons (B d : ℕ) (ds : List ℕ) :
    packDigits B (d :: ds) = d + B * packDigits B ds := rfl

@[simp] theorem unpackDigits_length (B m x : ℕ) :
    (unpackDigits B m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [unpackDigits, ih]

theorem unpackDigits_lt {B : ℕ} (hB : 0 < B) (m x : ℕ) :
    ∀ d ∈ unpackDigits B m x, d < B := by
  induction m generalizing x with
  | zero => intro d hd; cases hd
  | succ m ih =>
    intro d hd
    simp only [unpackDigits, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · exact Nat.mod_lt x hB
    · exact ih (x / B) d hd'

theorem packDigits_lt {B : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < B) :
    packDigits B ds < B ^ ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : d < B := hds d (by simp)
    have hrec : packDigits B ds < B ^ ds.length := ih fun x hx => hds x (by simp [hx])
    simp only [packDigits_cons, List.length_cons, pow_succ']
    have hmul : B * (packDigits B ds + 1) ≤ B * B ^ ds.length := Nat.mul_le_mul_left B hrec
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem packDigitsBounded_eq {B M : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < B)
    (hM : B ^ ds.length ≤ M) :
    packDigitsBounded B M ds = packDigits B ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : d < B := hds d (by simp)
    have hBpos : 1 ≤ B := by omega
    have hpow : B ^ ds.length ≤ B ^ (ds.length + 1) := by
      rw [pow_succ']; exact Nat.le_mul_of_pos_left _ hBpos
    have hrec := ih (fun x hx => hds x (by simp [hx])) (hpow.trans (by simpa using hM))
    have hlt : packDigits B (d :: ds) < B ^ (d :: ds).length := packDigits_lt hds
    simp only [packDigitsBounded, List.foldr_cons] at hrec ⊢
    rw [hrec]
    simp only [packDigits_cons, List.length_cons] at hlt hM ⊢
    exact Nat.min_eq_left (by omega)

theorem unpackDigits_packDigits {B : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < B) :
    unpackDigits B ds.length (packDigits B ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : d < B := hds d (by simp)
    have hB : 0 < B := by omega
    simp only [List.length_cons, packDigits_cons, unpackDigits]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
    congr 1
    exact ih fun x hx => hds x (by simp [hx])

theorem div_iter_packDigits_append {B : ℕ} {ds₁ ds₂ : List ℕ} (hds₁ : ∀ d ∈ ds₁, d < B) :
    (fun x => x / B)^[ds₁.length] (packDigits B (ds₁ ++ ds₂)) = packDigits B ds₂ := by
  induction ds₁ with
  | nil => rfl
  | cons d ds₁ ih =>
    have hd : d < B := hds₁ d (by simp)
    have hB : 0 < B := by omega
    simp only [List.length_cons, List.cons_append, packDigits_cons, Function.iterate_succ_apply]
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
    exact ih fun x hx => hds₁ x (by simp [hx])

theorem unpackDigits_packDigits_append {B : ℕ} {ds₁ ds₂ : List ℕ} (hds₁ : ∀ d ∈ ds₁, d < B) :
    unpackDigits B ds₁.length (packDigits B (ds₁ ++ ds₂)) = ds₁ := by
  induction ds₁ with
  | nil => rfl
  | cons d ds₁ ih =>
    have hd : d < B := hds₁ d (by simp)
    have hB : 0 < B := by omega
    simp only [List.length_cons, List.cons_append, packDigits_cons, unpackDigits]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
    congr 1
    exact ih fun x hx => hds₁ x (by simp [hx])

/-! ### Generic Ancestor Relation on Decreasing Parent Arrays -/

/-- One upward step towards target `u` along parent function `par` bounded by `bound`. -/
@[expose] def isAncStep (par : ℕ → ℕ) (bound u cur : ℕ) : ℕ :=
  if cur == u then u else if cur < bound then par cur else bound

theorem isAncStep_eq (par : ℕ → ℕ) (bound u cur : ℕ) :
    isAncStep par bound u cur =
      if cur == u then u else if cur < bound then par cur else bound := rfl

/-- Decide whether `u` is an ancestor of `v` in a tree on `{0, ..., bound - 1}` with parent
function `par`. -/
@[expose] def isAncFn (par : ℕ → ℕ) (bound u v : ℕ) : Bool :=
  ((isAncStep par bound u)^[bound] v) == u

theorem isAncFn_eq (par : ℕ → ℕ) (bound u v : ℕ) :
    isAncFn par bound u v = (((isAncStep par bound u)^[bound] v) == u) := rfl

private lemma isAncStep_self (par : ℕ → ℕ) (bound u : ℕ) :
    isAncStep par bound u u = u := by
  simp [isAncStep]

private lemma isAncStep_iter_self (par : ℕ → ℕ) (bound u n : ℕ) :
    (isAncStep par bound u)^[n] u = u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, isAncStep_self, ih]

private lemma isAncStep_ge (par : ℕ → ℕ) (bound u cur : ℕ) (hu : u < bound) (hcur : bound ≤ cur) :
    isAncStep par bound u cur = bound := by
  have hne : cur ≠ u := by omega
  simp [isAncStep, hne, Nat.not_lt.mpr hcur]

private lemma isAncStep_iter_ge (par : ℕ → ℕ) (bound u cur n : ℕ) (hu : u < bound)
    (hcur : bound ≤ cur) :
    bound ≤ (isAncStep par bound u)^[n] cur := by
  induction n generalizing cur with
  | zero => exact hcur
  | succ n ih =>
    rw [Function.iterate_succ_apply, isAncStep_ge par bound u cur hu hcur]
    exact ih bound le_rfl

private lemma isAncStep_iter_of_lt {par : ℕ → ℕ} {bound : ℕ}
    (h0 : bound ≤ par 0) (hdec : ∀ x, 0 < x → x < bound → par x < x)
    (u : ℕ) (hu : u < bound) :
    ∀ v < bound, ∀ n, v < n →
      (isAncStep par bound u)^[n] v = u ∨ bound ≤ (isAncStep par bound u)^[n] v := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hv n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply]
      by_cases heq : v = u
      · subst heq; left; rw [isAncStep_self, isAncStep_iter_self]
      · simp only [isAncStep, beq_iff_eq, heq, ↓reduceIte, hv]
        by_cases hv0 : v = 0
        · subst hv0; right; exact isAncStep_iter_ge par bound u (par 0) n hu h0
        · have hpos : 0 < v := Nat.pos_of_ne_zero hv0
          have hlt : par v < v := hdec v hpos hv
          exact ih (par v) hlt (hlt.trans hv) n (by omega)

private lemma isAncStep_iter_eq_iff_ge {par : ℕ → ℕ} {bound : ℕ}
    (h0 : bound ≤ par 0) (hdec : ∀ x, 0 < x → x < bound → par x < x)
    {u v : ℕ} (hu : u < bound) (hv : v < bound) {n m : ℕ} (hn : v < n) (hm : v < m) :
    ((isAncStep par bound u)^[n] v == u) = ((isAncStep par bound u)^[m] v == u) := by
  suffices h : ∀ k, v < k →
      ((isAncStep par bound u)^[k] v == u) = ((isAncStep par bound u)^[v + 1] v == u) by
    rw [h n hn, h m hm]
  intro k hk
  rcases isAncStep_iter_of_lt h0 hdec u hu v hv (v + 1) (Nat.lt_succ_self v) with hhit | hge
  · have hk' : k = (k - (v + 1)) + (v + 1) := by omega
    rw [hk', Function.iterate_add_apply, hhit, isAncStep_iter_self]
  · have hk' : k = (k - (v + 1)) + (v + 1) := by omega
    have hge' := isAncStep_iter_ge par bound u _ (k - (v + 1)) hu hge
    rw [hk', Function.iterate_add_apply]
    have h1 : (isAncStep par bound u)^[k - (v + 1)] ((isAncStep par bound u)^[v + 1] v) ≠ u := by
      omega
    have h2 : (isAncStep par bound u)^[v + 1] v ≠ u := by omega
    rw [beq_false_of_ne h1, beq_false_of_ne h2]

theorem isAncFn_self (par : ℕ → ℕ) (bound u : ℕ) :
    isAncFn par bound u u = true := by
  simp [isAncFn, isAncStep_iter_self]

theorem isAncFn_of_ge {par : ℕ → ℕ} {bound u v : ℕ} (hu : u < bound) (hv : bound ≤ v) :
    isAncFn par bound u v = false := by
  have hge := isAncStep_iter_ge par bound u v bound hu hv
  have hne : (isAncStep par bound u)^[bound] v ≠ u := by omega
  simp [isAncFn, hne]

theorem isAncFn_eq_true_iff {par : ℕ → ℕ} {bound : ℕ}
    (h0 : bound ≤ par 0) (hdec : ∀ x, 0 < x → x < bound → par x < x)
    {u v : ℕ} (hu : u < bound) (hv : v < bound) :
    isAncFn par bound u v = true ↔ u = v ∨ (0 < v ∧ isAncFn par bound u (par v) = true) := by
  by_cases heq : v = u
  · subst heq; simp [isAncFn_self]
  · constructor
    · intro h
      have hpos : 0 < v := by
        by_contra hnot
        have hv0 : v = 0 := by omega
        subst hv0
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bound ≠ 0)
        rw [isAncFn, Function.iterate_succ_apply] at h
        have hstep0 : isAncStep par (b + 1) u 0 = par 0 := by
          simp [isAncStep, heq, hv]
        rw [hstep0] at h
        have hge := isAncStep_iter_ge par (b + 1) u (par 0) b hu h0
        simp only [Nat.succ_eq_add_one, beq_iff_eq] at h
        omega
      right; refine ⟨hpos, ?_⟩
      have hpv : par v < v := hdec v hpos hv
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bound ≠ 0)
      rw [isAncFn, Function.iterate_succ_apply] at h
      have hstepv : isAncStep par (b + 1) u v = par v := by
        simp [isAncStep, heq, hv]
      rw [hstepv] at h
      have heqIter := isAncStep_iter_eq_iff_ge h0 hdec hu (hpv.trans hv)
        (n := b) (m := b + 1) (by omega) (by omega)
      rw [isAncFn, ← heqIter]
      exact h
    · rintro (rfl | ⟨hpos, hp⟩)
      · exact (heq rfl).elim
      · have hpv : par v < v := hdec v hpos hv
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bound ≠ 0)
        rw [isAncFn, Function.iterate_succ_apply]
        have hstepv : isAncStep par (b + 1) u v = par v := by
          simp [isAncStep, heq, hv]
        rw [hstepv]
        have heqIter := isAncStep_iter_eq_iff_ge h0 hdec hu (hpv.trans hv)
          (n := b) (m := b + 1) (by omega) (by omega)
        rw [heqIter]
        exact hp

theorem isAncFn_le {par : ℕ → ℕ} {bound : ℕ}
    (h0 : bound ≤ par 0) (hdec : ∀ x, 0 < x → x < bound → par x < x)
    {u v : ℕ} (hu : u < bound) (hv : v < bound) (h : isAncFn par bound u v = true) :
    u ≤ v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [isAncFn_eq_true_iff h0 hdec hu hv] at h
    rcases h with rfl | ⟨hpos, hp⟩
    · exact le_rfl
    · have hpv := hdec v hpos hv
      have := ih (par v) hpv (hpv.trans hv) hp
      omega

theorem isAncFn_zero {par : ℕ → ℕ} {bound : ℕ}
    (h0 : bound ≤ par 0) (hdec : ∀ x, 0 < x → x < bound → par x < x)
    {v : ℕ} (hv : v < bound) :
    isAncFn par bound 0 v = true := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [isAncFn_eq_true_iff h0 hdec (by omega) hv]
    by_cases hv0 : v = 0
    · left; exact hv0.symm
    · right
      have hpos : 0 < v := Nat.pos_of_ne_zero hv0
      have hpv := hdec v hpos hv
      exact ⟨hpos, ih (par v) hpv (hpv.trans hv)⟩

theorem isAncFn_trans {par : ℕ → ℕ} {bound : ℕ}
    (h0 : bound ≤ par 0) (hdec : ∀ x, 0 < x → x < bound → par x < x)
    {u v w : ℕ} (hu : u < bound) (hv : v < bound) (hw : w < bound)
    (huv : isAncFn par bound u v = true) (hvw : isAncFn par bound v w = true) :
    isAncFn par bound u w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [isAncFn_eq_true_iff h0 hdec hv hw] at hvw
    rcases hvw with rfl | ⟨hpos, hp⟩
    · exact huv
    · rw [isAncFn_eq_true_iff h0 hdec hu hw]
      right
      have hpw := hdec w hpos hw
      exact ⟨hpos, ih (par w) hpw (hpw.trans hw) hp⟩

theorem isAncFn_comparable {par : ℕ → ℕ} {bound : ℕ}
    (h0 : bound ≤ par 0) (hdec : ∀ x, 0 < x → x < bound → par x < x)
    {u₁ u₂ v : ℕ} (hu₁ : u₁ < bound) (hu₂ : u₂ < bound) (hv : v < bound)
    (h1 : isAncFn par bound u₁ v = true) (h2 : isAncFn par bound u₂ v = true) :
    isAncFn par bound u₁ u₂ = true ∨ isAncFn par bound u₂ u₁ = true := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [isAncFn_eq_true_iff h0 hdec hu₁ hv] at h1
    rw [isAncFn_eq_true_iff h0 hdec hu₂ hv] at h2
    rcases h1 with rfl | ⟨hpos, hp1⟩
    · rcases h2 with rfl | ⟨hpos2, hp2⟩
      · left; exact isAncFn_self par bound _
      · right; exact (isAncFn_eq_true_iff h0 hdec hu₂ hv).mpr (Or.inr ⟨hpos2, hp2⟩)
    · rcases h2 with rfl | ⟨_, hp2⟩
      · left; exact (isAncFn_eq_true_iff h0 hdec hu₁ hv).mpr (Or.inr ⟨hpos, hp1⟩)
      · have hpv := hdec v hpos hv
        exact ih (par v) hpv (hpv.trans hv) hp1 hp2

/-! ### Compact `N`-Node Safra–Piterman Trees -/

/-- Compact Safra–Piterman tree state for an `N`-state NBW. Active nodes are `0, ..., k - 1`,
`parent v` stores the parent index (`N` for root/inactive), `loc q` stores the unique deepest
active node owning `q` (`N` if absent from the root), and `prio` stores the transition priority
emitted on entry. -/
@[ext]
structure PitermanTree (N : ℕ) where
  /-- Number of active nodes (`≤ N`). -/
  k : ℕ
  /-- Parent array (`parent v < v` for `0 < v < k`, `N` otherwise). -/
  parent : Fin N → ℕ
  /-- Deepest-node assignment (`loc q < k` or `loc q = N`). -/
  loc : Fin N → ℕ
  /-- Min-parity priority emitted on the entering transition (`< 2 * N + 2`). -/
  prio : ℕ

/-- Range-boundedness invariant ensuring mixed-radix packing fits in `pitermanNumStates N`. -/
@[expose] def PitermanTree.Bounded {N : ℕ} (T : PitermanTree N) : Prop :=
  T.k ≤ N ∧ (∀ v, T.parent v ≤ N) ∧ (∀ q, T.loc q ≤ N) ∧ T.prio < 2 * N + 2

/-- Full Safra–Piterman structural validity invariant. -/
@[expose] def PitermanTree.Valid {N : ℕ} (T : PitermanTree N) : Prop :=
  T.k ≤ N ∧
  (∀ v : Fin N, if 0 < v.val ∧ v.val < T.k then T.parent v < v.val else T.parent v = N) ∧
  (∀ q : Fin N, T.loc q < T.k ∨ T.loc q = N) ∧
  (∀ v : ℕ, v < T.k → ∃ q : Fin N, T.loc q = v) ∧
  T.prio < 2 * N + 2

theorem PitermanTree.Valid.bounded {N : ℕ} {T : PitermanTree N} (h : T.Valid) : T.Bounded := by
  obtain ⟨hk, hpar, hloc, _, hpr⟩ := h
  refine ⟨hk, fun v => ?_, fun q => ?_, hpr⟩
  · have hv := hpar v
    split_ifs at hv <;> omega
  · rcases hloc q with hlt | heq <;> omega

/-- Total number of packed Piterman states for an `N`-state NBW. -/
@[expose] def pitermanNumStates (N : ℕ) : ℕ :=
  (2 * N + 2) * (N + 1) ^ (2 * N + 1)

theorem pitermanNumStates_eq (N : ℕ) :
    pitermanNumStates N = (2 * N + 2) * (N + 1) ^ (2 * N + 1) := rfl

theorem pitermanNumStates_pos (N : ℕ) : 0 < pitermanNumStates N := by
  unfold pitermanNumStates
  exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

/-- Pack a `PitermanTree N` into a natural number `< pitermanNumStates N`. -/
@[expose] def packPiterman {N : ℕ} (T : PitermanTree N) : ℕ :=
  let ds := T.k :: (List.finRange N).map T.parent ++ (List.finRange N).map T.loc
  T.prio + (2 * N + 2) * packDigits (N + 1) ds

theorem packPiterman_eq {N : ℕ} (T : PitermanTree N) :
    packPiterman T =
      T.prio + (2 * N + 2) *
        packDigits (N + 1) (T.k :: (List.finRange N).map T.parent ++ (List.finRange N).map T.loc) :=
  rfl

/-- Unpack a natural number into a `PitermanTree N`. -/
@[expose] def unpackPiterman (N idx : ℕ) : PitermanTree N :=
  let prio := idx % (2 * N + 2)
  let rest := idx / (2 * N + 2)
  let k := rest % (N + 1)
  let rest₁ := rest / (N + 1)
  let parList := unpackDigits (N + 1) N rest₁
  let rest₂ := (fun x => x / (N + 1))^[N] rest₁
  let locList := unpackDigits (N + 1) N rest₂
  { k := k
    parent := fun v => parList.getD v.val N
    loc := fun q => locList.getD q.val N
    prio := prio }

theorem unpackPiterman_k (N idx : ℕ) :
    (unpackPiterman N idx).k = idx / (2 * N + 2) % (N + 1) := rfl

theorem unpackPiterman_parent (N idx : ℕ) (v : Fin N) :
    (unpackPiterman N idx).parent v =
      (unpackDigits (N + 1) N (idx / (2 * N + 2) / (N + 1))).getD v.val N := rfl

theorem unpackPiterman_loc (N idx : ℕ) (q : Fin N) :
    (unpackPiterman N idx).loc q =
      (unpackDigits (N + 1) N
        ((fun x => x / (N + 1))^[N] (idx / (2 * N + 2) / (N + 1)))).getD q.val N := rfl

theorem unpackPiterman_prio (N idx : ℕ) :
    (unpackPiterman N idx).prio = idx % (2 * N + 2) := rfl

theorem packPiterman_lt {N : ℕ} {T : PitermanTree N} (h : T.Bounded) :
    packPiterman T < pitermanNumStates N := by
  obtain ⟨hk, hpar, hloc, hpr⟩ := h
  unfold packPiterman pitermanNumStates
  set ds := T.k :: (List.finRange N).map T.parent ++ (List.finRange N).map T.loc
  have hlen : ds.length = 2 * N + 1 := by
    simp only [ds, List.cons_append, List.length_cons, List.length_append, List.length_map,
      List.length_finRange]
    omega
  have hds : ∀ d ∈ ds, d < N + 1 := by
    intro d hd
    simp only [ds, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at hd
    rcases hd with rfl | ⟨v, rfl⟩ | ⟨q, rfl⟩
    · omega
    · have := hpar v; omega
    · have := hloc q; omega
  have hpack : packDigits (N + 1) ds < (N + 1) ^ (2 * N + 1) := by
    rw [← hlen]; exact packDigits_lt hds
  have hmul : (2 * N + 2) * (packDigits (N + 1) ds + 1) ≤
      (2 * N + 2) * (N + 1) ^ (2 * N + 1) := Nat.mul_le_mul_left _ hpack
  dsimp only
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem unpackPiterman_bounded (N idx : ℕ) : (unpackPiterman N idx).Bounded := by
  unfold unpackPiterman PitermanTree.Bounded
  dsimp only
  refine ⟨Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)), fun v => ?_, fun q => ?_,
    Nat.mod_lt _ (by omega)⟩
  · have hlt := unpackDigits_lt (B := N + 1) (by omega) N (idx / (2 * N + 2) / (N + 1))
    have hlen : (unpackDigits (N + 1) N (idx / (2 * N + 2) / (N + 1))).length = N :=
      unpackDigits_length _ _ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have := hlt _ (List.getElem_mem (l := unpackDigits (N + 1) N (idx / (2 * N + 2) / (N + 1)))
      (n := v.val) (by omega))
    omega
  · have hlt := unpackDigits_lt (B := N + 1) (by omega) N
      ((fun x => x / (N + 1))^[N] (idx / (2 * N + 2) / (N + 1)))
    have hlen : (unpackDigits (N + 1) N
        ((fun x => x / (N + 1))^[N] (idx / (2 * N + 2) / (N + 1)))).length = N :=
      unpackDigits_length _ _ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have := hlt _ (List.getElem_mem
      (l := unpackDigits (N + 1) N ((fun x => x / (N + 1))^[N] (idx / (2 * N + 2) / (N + 1))))
      (n := q.val) (by omega))
    omega

theorem unpackPiterman_packPiterman {N : ℕ} {T : PitermanTree N} (h : T.Bounded) :
    unpackPiterman N (packPiterman T) = T := by
  obtain ⟨hk, hpar, hloc, hpr⟩ := h
  unfold unpackPiterman packPiterman
  set pL := (List.finRange N).map T.parent
  set lL := (List.finRange N).map T.loc
  have hpLen : pL.length = N := by simp [pL]
  have hlLen : lL.length = N := by simp [lL]
  have hpB : ∀ d ∈ pL, d < N + 1 := by
    intro d hd; simp only [pL, List.mem_map, List.mem_finRange, true_and] at hd
    rcases hd with ⟨v, rfl⟩; have := hpar v; omega
  have hlB : ∀ d ∈ lL, d < N + 1 := by
    intro d hd; simp only [lL, List.mem_map, List.mem_finRange, true_and] at hd
    rcases hd with ⟨q, rfl⟩; have := hloc q; omega
  have hprio : (T.prio + (2 * N + 2) * packDigits (N + 1) (T.k :: pL ++ lL)) % (2 * N + 2) =
      T.prio := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpr]
  have hrest : (T.prio + (2 * N + 2) * packDigits (N + 1) (T.k :: pL ++ lL)) / (2 * N + 2) =
      packDigits (N + 1) (T.k :: pL ++ lL) := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hpr, Nat.zero_add]
  have hkEq : packDigits (N + 1) (T.k :: pL ++ lL) % (N + 1) = T.k := by
    simp only [List.cons_append, packDigits_cons]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hrest1 : packDigits (N + 1) (T.k :: pL ++ lL) / (N + 1) = packDigits (N + 1) (pL ++ lL) := by
    simp only [List.cons_append, packDigits_cons]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hparList : unpackDigits (N + 1) N (packDigits (N + 1) (pL ++ lL)) = pL := by
    have h1 := unpackDigits_packDigits_append (B := N + 1) (ds₂ := lL) hpB
    rwa [hpLen] at h1
  have hrest2 : (fun x => x / (N + 1))^[N] (packDigits (N + 1) (pL ++ lL)) =
      packDigits (N + 1) lL := by
    have h1 := div_iter_packDigits_append (B := N + 1) (ds₂ := lL) hpB
    rwa [hpLen] at h1
  have hlocList : unpackDigits (N + 1) N (packDigits (N + 1) lL) = lL := by
    have h1 := unpackDigits_packDigits (B := N + 1) hlB
    rwa [hlLen] at h1
  apply PitermanTree.ext
  · dsimp only; rw [hrest, hkEq]
  · funext v; dsimp only
    rw [hrest, hrest1, hparList]
    simp [pL, List.getD_eq_getElem?_getD]
  · funext q; dsimp only
    rw [hrest, hrest1, hrest2, hlocList]
    simp [lL, List.getD_eq_getElem?_getD]
  · exact hprio

theorem packPiterman_mod {N : ℕ} {T : PitermanTree N} (hpr : T.prio < 2 * N + 2) :
    packPiterman T % (2 * N + 2) = T.prio := by
  unfold packPiterman
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpr]

/-! ### Piterman Initial Tree & 5-Micro-Step Transition -/

/-- Totalized parent function of `T : PitermanTree N`. -/
@[expose] def PitermanTree.parFn {N : ℕ} (T : PitermanTree N) (x : ℕ) : ℕ :=
  if h : x < N then T.parent ⟨x, h⟩ else N

theorem PitermanTree.parFn_eq {N : ℕ} (T : PitermanTree N) (x : ℕ) :
    T.parFn x = if h : x < N then T.parent ⟨x, h⟩ else N := rfl

/-- Membership of NBW state `q` in the label of active node `v` of `T`. -/
@[expose] def PitermanTree.inLabel {N : ℕ} (T : PitermanTree N) (v : ℕ) (q : Fin N) : Bool :=
  decide (v < T.k) && isAncFn T.parFn T.k v (T.loc q)

theorem PitermanTree.inLabel_eq {N : ℕ} (T : PitermanTree N) (v : ℕ) (q : Fin N) :
    T.inLabel v q = (decide (v < T.k) && isAncFn T.parFn T.k v (T.loc q)) := rfl

/-- Initial Piterman tree for NBW `B`. -/
@[expose] def pitermanInit {A : ℕ} (B : NBW A) : PitermanTree B.numStates where
  k := if (List.finRange B.numStates).any (fun q => B.init q) then 1 else 0
  parent _ := B.numStates
  loc q := if B.init q then 0 else B.numStates
  prio := 2 * B.numStates + 1

theorem pitermanInit_k {A : ℕ} (B : NBW A) :
    (pitermanInit B).k = if (List.finRange B.numStates).any (fun q => B.init q) then 1 else 0 := rfl

theorem pitermanInit_parent {A : ℕ} (B : NBW A) (v : Fin B.numStates) :
    (pitermanInit B).parent v = B.numStates := rfl

theorem pitermanInit_loc {A : ℕ} (B : NBW A) (q : Fin B.numStates) :
    (pitermanInit B).loc q = if B.init q then 0 else B.numStates := rfl

theorem pitermanInit_prio {A : ℕ} (B : NBW A) :
    (pitermanInit B).prio = 2 * B.numStates + 1 := rfl

/-- Expanded parent function after spawning accepting children `k + v` for `v < k`. -/
@[expose] def pitPar1 {N : ℕ} (T : PitermanTree N) (x : ℕ) : ℕ :=
  if x = 0 then 2 * N
  else if x < T.k then T.parFn x
  else if x < 2 * T.k then x - T.k
  else 2 * N

theorem pitPar1_eq {N : ℕ} (T : PitermanTree N) (x : ℕ) :
    pitPar1 T x =
      if x = 0 then 2 * N
      else if x < T.k then T.parFn x
      else if x < 2 * T.k then x - T.k
      else 2 * N := rfl

/-- Micro-step 1: image label `L₁(x)` for old nodes `x < k` and spawned children `k ≤ x < 2k`. -/
@[expose] def pitInL1 {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (x : ℕ) (q' : Fin B.numStates) : Bool :=
  if x < T.k then
    (List.finRange B.numStates).any (fun q => T.inLabel x q && B.step q a q')
  else if x < 2 * T.k then
    B.accept q' && (List.finRange B.numStates).any (fun q => T.inLabel (x - T.k) q && B.step q a q')
  else false

theorem pitInL1_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (x : ℕ) (q' : Fin B.numStates) :
    pitInL1 B T a x q' =
      if x < T.k then
        (List.finRange B.numStates).any (fun q => T.inLabel x q && B.step q a q')
      else if x < 2 * T.k then
        B.accept q' &&
          (List.finRange B.numStates).any (fun q => T.inLabel (x - T.k) q && B.step q a q')
      else false := rfl

/-- Smallest child `c < 2k` of `cur` containing `q'` in `L₁`, defaulting to `cur`. -/
@[expose] def pitFirstChild {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (q' : Fin B.numStates) (cur : ℕ) : ℕ :=
  ((List.range (2 * T.k)).find? (fun c => (pitPar1 T c == cur) && pitInL1 B T a c q')).getD cur

theorem pitFirstChild_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (q' : Fin B.numStates) (cur : ℕ) :
    pitFirstChild B T a q' cur =
      ((List.range (2 * T.k)).find?
        (fun c => (pitPar1 T c == cur) && pitInL1 B T a c q')).getD cur := rfl

/-- Micro-step 2: deepest node containing `q'` after top-down left-to-right disjointification. -/
@[expose] def pitLoc2 {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (q' : Fin B.numStates) : ℕ :=
  if 0 < T.k ∧ pitInL1 B T a 0 q' = true then
    (pitFirstChild B T a q')^[B.numStates] 0
  else 2 * B.numStates

theorem pitLoc2_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (q' : Fin B.numStates) :
    pitLoc2 B T a q' =
      if 0 < T.k ∧ pitInL1 B T a 0 q' = true then
        (pitFirstChild B T a q')^[B.numStates] 0
      else 2 * B.numStates := rfl

/-- Nonemptiness of node `x < 2k` after horizontal disjointification. -/
@[expose] def pitNonempty2 {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (x : ℕ) : Bool :=
  decide (x < 2 * T.k) &&
    (List.finRange B.numStates).any (fun q' => isAncFn (pitPar1 T) (2 * T.k) x (pitLoc2 B T a q'))

theorem pitNonempty2_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) (x : ℕ) :
    pitNonempty2 B T a x =
      (decide (x < 2 * T.k) &&
        (List.finRange B.numStates).any
          (fun q' => isAncFn (pitPar1 T) (2 * T.k) x (pitLoc2 B T a q'))) := rfl

/-- Greening predicate: `L₂(x) ≠ ∅` and every state in `L₂(x)` descends strictly below `x`. -/
@[expose] def pitGreen {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (x : ℕ) : Bool :=
  pitNonempty2 B T a x && (List.finRange B.numStates).all (fun q' => pitLoc2 B T a q' != x)

theorem pitGreen_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) (x : ℕ) :
    pitGreen B T a x =
      (pitNonempty2 B T a x &&
        (List.finRange B.numStates).all (fun q' => pitLoc2 B T a q' != x)) := rfl

/-- Micro-step 3: collapse `loc₂ q'` to its highest (smallest-index) green ancestor, if any. -/
@[expose] def pitLoc3 {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (q' : Fin B.numStates) : ℕ :=
  let v := pitLoc2 B T a q'
  if v < 2 * T.k then
    ((List.range (2 * T.k)).find?
      (fun x => isAncFn (pitPar1 T) (2 * T.k) x v && pitGreen B T a x)).getD v
  else 2 * B.numStates

theorem pitLoc3_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (q' : Fin B.numStates) :
    pitLoc3 B T a q' =
      let v := pitLoc2 B T a q'
      if v < 2 * T.k then
        ((List.range (2 * T.k)).find?
          (fun x => isAncFn (pitPar1 T) (2 * T.k) x v && pitGreen B T a x)).getD v
      else 2 * B.numStates := rfl

/-- Survival predicate: node `x < 2k` survives greening and emptiness pruning. -/
@[expose] def pitAlive {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (x : ℕ) : Bool :=
  decide (x < 2 * T.k) && (List.finRange B.numStates).any (fun q' => pitLoc3 B T a q' == x)

theorem pitAlive_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) (x : ℕ) :
    pitAlive B T a x =
      (decide (x < 2 * T.k) &&
        (List.finRange B.numStates).any (fun q' => pitLoc3 B T a q' == x)) := rfl

/-- Order-preserving rank (new index) of node `x`. -/
@[expose] def pitRank {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (x : ℕ) : ℕ :=
  ((List.range x).filter (fun y => pitAlive B T a y)).length

theorem pitRank_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) (x : ℕ) :
    pitRank B T a x = ((List.range x).filter (fun y => pitAlive B T a y)).length := rfl

/-- Inverse of `pitRank` on surviving nodes. -/
@[expose] def pitInvRank {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (v' : ℕ) : ℕ :=
  ((List.range (2 * T.k)).find? (fun x => pitAlive B T a x && (pitRank B T a x == v'))).getD
    (2 * B.numStates)

theorem pitInvRank_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) (v' : ℕ) :
    pitInvRank B T a v' =
      ((List.range (2 * T.k)).find? (fun x => pitAlive B T a x && (pitRank B T a x == v'))).getD
        (2 * B.numStates) := rfl

/-- Smallest dead old node `e < k` (or `N` if all old nodes survive). -/
@[expose] def pitE {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) : ℕ :=
  ((List.range T.k).find? (fun v => !pitAlive B T a v)).getD B.numStates

theorem pitE_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    pitE B T a = ((List.range T.k).find? (fun v => !pitAlive B T a v)).getD B.numStates := rfl

/-- Smallest surviving green old node `f < k` (or `N` if none). -/
@[expose] def pitF {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) : ℕ :=
  ((List.range T.k).find? (fun v => pitAlive B T a v && pitGreen B T a v)).getD B.numStates

theorem pitF_eq {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    pitF B T a =
      ((List.range T.k).find? (fun v => pitAlive B T a v && pitGreen B T a v)).getD B.numStates :=
  rfl

/-- Single Safra–Piterman transition step on letter `a : Fin A`. -/
@[expose] def pitermanStep {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    PitermanTree B.numStates :=
  let k' := pitRank B T a (2 * T.k)
  let e := pitE B T a
  let f := pitF B T a
  { k := k'
    parent := fun v' =>
      if 0 < v'.val ∧ v'.val < k' then pitRank B T a (pitPar1 T (pitInvRank B T a v'.val))
      else B.numStates
    loc := fun q' =>
      let v := pitLoc3 B T a q'
      if v < 2 * T.k then pitRank B T a v else B.numStates
    prio := min (2 * e + 1) (2 * f + 2) }

theorem pitermanStep_k {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    (pitermanStep B T a).k = pitRank B T a (2 * T.k) := rfl

theorem pitermanStep_parent {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (v' : Fin B.numStates) :
    (pitermanStep B T a).parent v' =
      if 0 < v'.val ∧ v'.val < pitRank B T a (2 * T.k) then
        pitRank B T a (pitPar1 T (pitInvRank B T a v'.val))
      else B.numStates := rfl

theorem pitermanStep_loc {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (q' : Fin B.numStates) :
    (pitermanStep B T a).loc q' =
      if pitLoc3 B T a q' < 2 * T.k then pitRank B T a (pitLoc3 B T a q') else B.numStates := rfl

theorem pitermanStep_prio {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A) :
    (pitermanStep B T a).prio = min (2 * pitE B T a + 1) (2 * pitF B T a + 2) := rfl

/-! ### Structural Invariants of `pitermanInit` and `pitermanStep` -/

theorem pitermanInit_valid {A : ℕ} (B : NBW A) : (pitermanInit B).Valid := by
  unfold pitermanInit PitermanTree.Valid
  by_cases h : (List.finRange B.numStates).any (fun q => B.init q) = true
  · simp only [h, ↓reduceIte]
    have hEx : ∃ q : Fin B.numStates, B.init q = true := by
      simpa [List.any_eq_true] using h
    obtain ⟨q₀, hq₀⟩ := hEx
    have hN : 1 ≤ B.numStates := by have := q₀.isLt; omega
    refine ⟨hN, fun v => ?_, fun q => ?_, fun v hv => ?_, by omega⟩
    · split_ifs with hc; omega
    · split_ifs <;> simp
    · have hv0 : v = 0 := by omega
      subst hv0
      exact ⟨q₀, by simp [hq₀]⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hNone : ∀ q : Fin B.numStates, B.init q = false := by
      intro q
      cases hq : B.init q with
      | false => rfl
      | true =>
        exfalso; apply h
        rw [List.any_eq_true]
        exact ⟨q, List.mem_finRange q, hq⟩
    refine ⟨Nat.zero_le _, fun v => ?_, fun q => ?_, fun v hv => by omega, by omega⟩
    · split_ifs with hc; omega
    · right; simp [hNone q]

theorem pitermanInit_inLabel_zero {A : ℕ} (B : NBW A) (q : Fin B.numStates) :
    (pitermanInit B).inLabel 0 q = B.init q := by
  unfold PitermanTree.inLabel pitermanInit
  cases hq : B.init q with
  | true =>
    have hany : (List.finRange B.numStates).any (fun q => B.init q) = true := by
      rw [List.any_eq_true]; exact ⟨q, List.mem_finRange q, hq⟩
    simp [hany, hq, isAncFn_self]
  | false =>
    by_cases hany : (List.finRange B.numStates).any (fun q => B.init q) = true
    · simp only [hany, ↓reduceIte, hq, Bool.false_eq_true, Nat.zero_lt_one, decide_true,
        Bool.true_and]
      have hN : 1 ≤ B.numStates := by
        rw [List.any_eq_true] at hany; obtain ⟨q₀, _, _⟩ := hany; have := q₀.isLt; omega
      exact isAncFn_of_ge (by omega) hN
    · simp [hany]

theorem pitRank_le_numStates {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (x : ℕ) : pitRank B T a x ≤ B.numStates := by
  unfold pitRank
  let S : Finset ℕ := (Finset.range x).filter (fun y => pitAlive B T a y = true)
  have hcard : ((List.range x).filter (fun y => pitAlive B T a y)).length = S.card := by
    have hnd : ((List.range x).filter (fun y => pitAlive B T a y)).Nodup :=
      (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext y; simp [S]
  rw [hcard]
  have hsub : S ⊆ Finset.image (pitLoc3 B T a) Finset.univ := by
    intro y hy
    simp only [S, Finset.mem_filter, Finset.mem_range, pitAlive, Bool.and_eq_true,
      List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at hy
    obtain ⟨_, _, q', hq'⟩ := hy
    exact Finset.mem_image.mpr ⟨q', Finset.mem_univ q', hq'⟩
  calc S.card ≤ (Finset.image (pitLoc3 B T a) Finset.univ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin B.numStates)).card := Finset.card_image_le
    _ = B.numStates := by simp

theorem pitE_le {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (hk : T.k ≤ B.numStates) : pitE B T a ≤ B.numStates := by
  unfold pitE
  cases h : (List.range T.k).find? (fun v => !pitAlive B T a v) with
  | none => simp
  | some v =>
    have hmem := List.mem_of_find?_eq_some h
    simp only [List.mem_range] at hmem
    simp only [Option.getD_some]; omega

theorem pitermanStep_bounded {A : ℕ} (B : NBW A) (T : PitermanTree B.numStates) (a : Fin A)
    (hk : T.k ≤ B.numStates) : (pitermanStep B T a).Bounded := by
  unfold pitermanStep PitermanTree.Bounded
  dsimp only
  refine ⟨pitRank_le_numStates B T a _, fun v' => ?_, fun q' => ?_, ?_⟩
  · split_ifs
    · exact pitRank_le_numStates B T a _
    · exact le_rfl
  · split_ifs
    · exact pitRank_le_numStates B T a _
    · exact le_rfl
  · have he := pitE_le B T a hk
    exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)

/-- Parent hypotheses for `T.parFn` on `T.k`. -/
theorem PitermanTree.Valid.parFn_zero {N : ℕ} {T : PitermanTree N} (h : T.Valid) :
    T.k ≤ T.parFn 0 := by
  obtain ⟨hk, hpar, _, _, _⟩ := h
  unfold PitermanTree.parFn
  split_ifs with h0
  · have := hpar ⟨0, h0⟩; simp only [lt_self_iff_false, false_and, ↓reduceIte] at this; omega
  · exact hk

theorem PitermanTree.Valid.parFn_dec {N : ℕ} {T : PitermanTree N} (h : T.Valid) :
    ∀ x, 0 < x → x < T.k → T.parFn x < x := by
  obtain ⟨hk, hpar, _, _, _⟩ := h
  intro x hpos hlt
  have hxN : x < N := lt_of_lt_of_le hlt hk
  unfold PitermanTree.parFn
  simp only [hxN, ↓reduceDIte]
  have := hpar ⟨x, hxN⟩
  simpa [hpos, hlt] using this

/-- Parent hypotheses for `pitPar1 T` on `2 * T.k`. -/
theorem PitermanTree.Valid.pitPar1_zero {N : ℕ} {T : PitermanTree N} (h : T.Valid) :
    2 * T.k ≤ pitPar1 T 0 := by
  have hk := h.1
  unfold pitPar1; simp; omega

theorem PitermanTree.Valid.pitPar1_dec {N : ℕ} {T : PitermanTree N} (h : T.Valid) :
    ∀ x, 0 < x → x < 2 * T.k → pitPar1 T x < x := by
  intro x hpos hlt
  unfold pitPar1
  have hne : x ≠ 0 := by omega
  simp only [hne, ↓reduceIte, hlt]
  split_ifs with h1
  · exact h.parFn_dec x hpos h1
  · omega

theorem PitermanTree.Valid.pitPar1_lt_k {N : ℕ} {T : PitermanTree N} (h : T.Valid)
    {x : ℕ} (hpos : 0 < x) (hlt : x < 2 * T.k) : pitPar1 T x < T.k := by
  unfold pitPar1
  have hne : x ≠ 0 := by omega
  simp only [hne, ↓reduceIte, hlt]
  split_ifs with h1
  · exact (h.parFn_dec x hpos h1).trans h1
  · omega

private lemma pitFirstChild_spec {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates}
    (hT : T.Valid) (a : Fin A) (q' : Fin B.numStates) {cur : ℕ} (hcur : cur < 2 * T.k) :
    (pitFirstChild B T a q' cur = cur ∧
      ∀ c < 2 * T.k, pitPar1 T c = cur → pitInL1 B T a c q' = false) ∨
    (cur < pitFirstChild B T a q' cur ∧ pitFirstChild B T a q' cur < 2 * T.k ∧
      pitPar1 T (pitFirstChild B T a q' cur) = cur ∧
      pitInL1 B T a (pitFirstChild B T a q' cur) q' = true ∧
      ∀ y < pitFirstChild B T a q' cur, pitPar1 T y = cur → pitInL1 B T a y q' = false) := by
  unfold pitFirstChild
  cases hf : (List.range (2 * T.k)).find?
      (fun c => (pitPar1 T c == cur) && pitInL1 B T a c q') with
  | none =>
    left; refine ⟨rfl, fun c hc hpar => ?_⟩
    have hfalse := List.find?_eq_none.mp hf c (List.mem_range.mpr hc)
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hfalse
    cases hl : pitInL1 B T a c q'
    · rfl
    · exact (hfalse hpar hl).elim
  | some c =>
    right
    simp only [Option.getD_some]
    have hmem : c < 2 * T.k := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hcpos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      subst hc0
      have := hT.pitPar1_zero
      omega
    have hlt : cur < c := by rw [← hpred.1]; exact hT.pitPar1_dec c hcpos hmem
    refine ⟨hlt, hmem, hpred.1, hpred.2, fun y hy hpy => ?_⟩
    obtain ⟨_, idx, hidxLt, hcEq, hfirst⟩ := List.find?_eq_some_iff_getElem.mp hf
    have hidxEq : idx = c := by simpa [List.getElem_range] using hcEq
    have hyNeg := hfirst y (by omega)
    simp only [List.getElem_range] at hyNeg
    cases hl : pitInL1 B T a y q'
    · rfl
    · simp [hpy, hl] at hyNeg

/-- `pitLoc2` reaches a fixed point of `pitFirstChild` within `N` steps. -/
theorem pitLoc2_fixed {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) (q' : Fin B.numStates) (h0 : 0 < T.k ∧ pitInL1 B T a 0 q' = true) :
    let v := pitLoc2 B T a q'
    v < 2 * T.k ∧ pitInL1 B T a v q' = true ∧
      ∀ c < 2 * T.k, pitPar1 T c = v → pitInL1 B T a c q' = false := by
  have hstep : ∀ n, (pitFirstChild B T a q')^[n] 0 < 2 * T.k ∧
      pitInL1 B T a ((pitFirstChild B T a q')^[n] 0) q' = true := by
    intro n
    induction n with
    | zero => simp only [Function.iterate_zero_apply]; exact ⟨by omega, h0.2⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases pitFirstChild_spec B hT a q' ih.1 with ⟨heq, _⟩ | ⟨_, hlt, _, hl, _⟩
      · rw [heq]; exact ih
      · exact ⟨hlt, hl⟩
  have hfix : pitFirstChild B T a q' ((pitFirstChild B T a q')^[B.numStates] 0) =
      (pitFirstChild B T a q')^[B.numStates] 0 := by
    by_contra hne
    have hstrict : ∀ n ≤ B.numStates,
        pitFirstChild B T a q' ((pitFirstChild B T a q')^[n] 0) ≠
          (pitFirstChild B T a q')^[n] 0 := by
      intro n hn heq
      have hconst : ∀ m, (pitFirstChild B T a q')^[m + n] 0 =
          (pitFirstChild B T a q')^[n] 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Nat.succ_add, Function.iterate_succ_apply', ihm, heq]
      have hN := hconst (B.numStates - n)
      have hN1 := hconst (B.numStates - n + 1)
      have h1 : B.numStates - n + n = B.numStates := by omega
      have h2 : B.numStates - n + 1 + n = B.numStates + 1 := by omega
      rw [h1] at hN; rw [h2, Function.iterate_succ_apply'] at hN1
      exact hne (hN1.trans hN.symm)
    have hinc : ∀ n ≤ B.numStates, n ≤ (pitFirstChild B T a q')^[n] 0 := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hlt : (pitFirstChild B T a q')^[n] 0 < (pitFirstChild B T a q')^[n + 1] 0 := by
          rw [Function.iterate_succ_apply']
          rcases pitFirstChild_spec B hT a q' (hstep n).1 with ⟨heq, _⟩ | ⟨hlt, _, _, _, _⟩
          · exact (hstrict n (by omega) heq).elim
          · exact hlt
        have := ih (by omega)
        omega
    rcases pitFirstChild_spec B hT a q' (hstep B.numStates).1 with
      ⟨heq, _⟩ | ⟨hlt, hlt2k, hpar, _, _⟩
    · exact hne heq
    · have hcpos : 0 < pitFirstChild B T a q' ((pitFirstChild B T a q')^[B.numStates] 0) := by
        omega
      have hparLtK := hT.pitPar1_lt_k hcpos hlt2k
      have hgeN := hinc B.numStates le_rfl
      have hkLeN := hT.1
      omega
  have hvEq : pitLoc2 B T a q' = (pitFirstChild B T a q')^[B.numStates] 0 := by
    simp [pitLoc2, h0]
  dsimp only
  rw [hvEq]
  refine ⟨(hstep B.numStates).1, (hstep B.numStates).2, ?_⟩
  rcases pitFirstChild_spec B hT a q' (hstep B.numStates).1 with ⟨_, hno⟩ | ⟨hlt, _, _, _, _⟩
  · exact hno
  · omega

/-- Exact top-down characterization of `L₂(x)`: `q'` lies in the subtree of `x` after
disjointification iff every node on the path from `0` to `x` is the smallest sibling containing
`q'` in `L₁`. -/
theorem isAncFn_pitLoc2_iff {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) (q' : Fin B.numStates) {x : ℕ} (hx : x < 2 * T.k) :
    isAncFn (pitPar1 T) (2 * T.k) x (pitLoc2 B T a q') = true ↔
      pitInL1 B T a x q' = true ∧
      (x = 0 ∨ (isAncFn (pitPar1 T) (2 * T.k) (pitPar1 T x) (pitLoc2 B T a q') = true ∧
        ∀ y < x, pitPar1 T y = pitPar1 T x → pitInL1 B T a y q' = false)) := by
  by_cases h0 : 0 < T.k ∧ pitInL1 B T a 0 q' = true
  · have hvEq : pitLoc2 B T a q' = (pitFirstChild B T a q')^[B.numStates] 0 := by
      simp [pitLoc2, h0]
    have hfix := pitLoc2_fixed B hT a q' h0
    have hancStep : ∀ n, ∀ z < 2 * T.k,
        isAncFn (pitPar1 T) (2 * T.k) z ((pitFirstChild B T a q')^[n] 0) = true →
        pitInL1 B T a z q' = true ∧
        (z = 0 ∨ (isAncFn (pitPar1 T) (2 * T.k) (pitPar1 T z)
          ((pitFirstChild B T a q')^[n] 0) = true ∧
          ∀ y < z, pitPar1 T y = pitPar1 T z → pitInL1 B T a y q' = false)) := by
      intro n
      induction n with
      | zero =>
        intro z hz hanc
        simp only [Function.iterate_zero_apply] at hanc
        have hle := isAncFn_le hT.pitPar1_zero hT.pitPar1_dec hz (by omega) hanc
        have hz0 : z = 0 := by omega
        subst hz0; exact ⟨h0.2, Or.inl rfl⟩
      | succ n ih =>
        intro z hz hanc
        have hstepn : (pitFirstChild B T a q')^[n] 0 < 2 * T.k := by
          have : ∀ m, (pitFirstChild B T a q')^[m] 0 < 2 * T.k := by
            intro m; induction m with
            | zero => simp only [Function.iterate_zero_apply]; omega
            | succ m ihm =>
              rw [Function.iterate_succ_apply']
              rcases pitFirstChild_spec B hT a q' ihm with ⟨heq, _⟩ | ⟨_, hlt, _, _, _⟩
              · rw [heq]; exact ihm
              · exact hlt
          exact this n
        rw [Function.iterate_succ_apply'] at hanc ⊢
        rcases pitFirstChild_spec B hT a q' hstepn with ⟨heq, _⟩ | ⟨hlt, hlt2k, hpar, hl, hmin⟩
        · rw [heq] at hanc ⊢; exact ih z hz hanc
        · rw [isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec hz hlt2k] at hanc
          rcases hanc with rfl | ⟨_, hancp⟩
          · refine ⟨hl, Or.inr ⟨?_, ?_⟩⟩
            · rw [hpar]
              exact (isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec hstepn hlt2k).mpr
                (Or.inr ⟨by omega, by rw [hpar]; exact isAncFn_self _ _ _⟩)
            · rw [hpar]; exact hmin
          · rw [hpar] at hancp
            obtain ⟨hlz, hrest⟩ := ih z hz hancp
            refine ⟨hlz, ?_⟩
            rcases hrest with rfl | ⟨hpa, hminz⟩
            · exact Or.inl rfl
            · by_cases hz0 : z = 0
              · exact Or.inl hz0
              · right
                refine ⟨?_, hminz⟩
                exact isAncFn_trans hT.pitPar1_zero hT.pitPar1_dec
                  ((hT.pitPar1_dec z (by omega) hz).trans hz)
                  hstepn hlt2k hpa
                  ((isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec hstepn hlt2k).mpr
                    (Or.inr ⟨by omega, by rw [hpar]; exact isAncFn_self _ _ _⟩))
    have hexChild : ∀ v < 2 * T.k, ∀ p < 2 * T.k,
        isAncFn (pitPar1 T) (2 * T.k) p v = true → p ≠ v →
        ∃ c < 2 * T.k, pitPar1 T c = p ∧ isAncFn (pitPar1 T) (2 * T.k) c v = true := by
      intro v
      induction v using Nat.strong_induction_on with
      | ind v ih =>
        intro hv p hp hanc hne
        rw [isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec hp hv] at hanc
        rcases hanc with rfl | ⟨hvpos, hancp⟩
        · exact (hne rfl).elim
        · by_cases hpeq : pitPar1 T v = p
          · exact ⟨v, hv, hpeq, isAncFn_self _ _ _⟩
          · have hlt := hT.pitPar1_dec v hvpos hv
            obtain ⟨c, hc, hpc, hcanc⟩ := ih (pitPar1 T v) hlt (hlt.trans hv) p hp hancp
              (Ne.symm hpeq)
            exact ⟨c, hc, hpc, (isAncFn_eq_true_iff hT.pitPar1_zero hT.pitPar1_dec hc hv).mpr
              (Or.inr ⟨hvpos, hcanc⟩)⟩
    constructor
    · intro hanc
      rw [hvEq] at hanc ⊢
      exact hancStep B.numStates x hx hanc
    · rintro ⟨hlx, hdisj⟩
      by_cases hx0 : x = 0
      · subst hx0; exact isAncFn_zero hT.pitPar1_zero hT.pitPar1_dec hfix.1
      · rcases hdisj with h0' | ⟨hparAnc, hmin⟩
        · exact (hx0 h0').elim
        · have hxpos : 0 < x := by omega
          have hpLt : pitPar1 T x < 2 * T.k := (hT.pitPar1_dec x hxpos hx).trans hx
          have hne : pitPar1 T x ≠ pitLoc2 B T a q' := by
            intro heq
            have hfalse := hfix.2.2 x hx heq
            rw [hlx] at hfalse; cases hfalse
          obtain ⟨c, hc, hpc, hcanc⟩ := hexChild _ hfix.1 _ hpLt hparAnc hne
          have hcfwd := hancStep B.numStates c hc (by rwa [← hvEq])
          have hcpos : 0 < c := by
            by_contra hc0
            have hcz : c = 0 := by omega
            subst hcz; have := hT.pitPar1_zero; omega
          rcases hcfwd.2 with hc0 | ⟨_, hcmin⟩
          · omega
          · have hceqx : c = x := by
              rcases lt_trichotomy c x with hlt | rfl | hgt
              · have := hmin c hlt hpc
                rw [hcfwd.1] at this; cases this
              · rfl
              · have := hcmin x hgt hpc.symm
                rw [hlx] at this; cases this
            rwa [← hceqx]
  · have hvEq : pitLoc2 B T a q' = 2 * B.numStates := by simp [pitLoc2, h0]
    have hge : 2 * T.k ≤ 2 * B.numStates := by have := hT.1; omega
    rw [hvEq, isAncFn_of_ge hx hge]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hlx
    rintro (rfl | ⟨hparAnc, _⟩)
    · exact h0 ⟨by omega, hlx⟩
    · by_cases hx0 : x = 0
      · subst hx0; exact h0 ⟨by omega, hlx⟩
      · have hpLt : pitPar1 T x < 2 * T.k := (hT.pitPar1_dec x (by omega) hx).trans hx
        rw [isAncFn_of_ge hpLt hge] at hparAnc
        exact Bool.false_ne_true hparAnc

theorem pitLoc2_lt_or_sentinel {A : ℕ} (B : NBW A) {T : PitermanTree B.numStates} (hT : T.Valid)
    (a : Fin A) (q' : Fin B.numStates) :
    pitLoc2 B T a q' < 2 * T.k ∨ pitLoc2 B T a q' = 2 * B.numStates := by
  by_cases h0 : 0 < T.k ∧ pitInL1 B T a 0 q' = true
  · left; exact (pitLoc2_fixed B hT a q' h0).1
  · right; simp [pitLoc2, h0]

/-! ### Piterman Determinization (`nbwToDPW`) -/

/-- Piterman determinization of an NBW `B` into a min-parity `DPW` on `pitermanNumStates N`
states. -/
@[expose] def nbwToDPW {A : ℕ} (B : NBW A) : DPW A where
  numStates := pitermanNumStates B.numStates
  init := ⟨packPiterman (pitermanInit B), packPiterman_lt (pitermanInit_valid B).bounded⟩
  step q a :=
    let T := unpackPiterman B.numStates q.val
    let T' := pitermanStep B T a
    ⟨packPiterman T', packPiterman_lt (pitermanStep_bounded B T a (unpackPiterman_bounded _ _).1)⟩
  prio q := q.val % (2 * B.numStates + 2)

/-- Unpacked Piterman tree run on `w : ℕ → Fin A`. -/
@[expose] def pitermanRun {A : ℕ} (B : NBW A) (w : ℕ → Fin A) : ℕ → PitermanTree B.numStates
  | 0 => pitermanInit B
  | t + 1 => pitermanStep B (pitermanRun B w t) (w t)

theorem pitermanRun_zero {A : ℕ} (B : NBW A) (w : ℕ → Fin A) :
    pitermanRun B w 0 = pitermanInit B := rfl

theorem pitermanRun_succ {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (t : ℕ) :
    pitermanRun B w (t + 1) = pitermanStep B (pitermanRun B w t) (w t) := rfl

theorem pitermanRun_bounded {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (t : ℕ) :
    (pitermanRun B w t).Bounded := by
  induction t with
  | zero => exact (pitermanInit_valid B).bounded
  | succ t ih => exact pitermanStep_bounded B (pitermanRun B w t) (w t) ih.1

theorem nbwToDPW_run_val {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (t : ℕ) :
    ((nbwToDPW B).run w t).val = packPiterman (pitermanRun B w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [DPW.run_succ]
    change packPiterman
        (pitermanStep B (unpackPiterman B.numStates ((nbwToDPW B).run w t).val) (w t)) =
      packPiterman (pitermanStep B (pitermanRun B w t) (w t))
    rw [ih, unpackPiterman_packPiterman (pitermanRun_bounded B w t)]

theorem nbwToDPW_prio_run {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (t : ℕ) :
    (nbwToDPW B).prio ((nbwToDPW B).run w t) = (pitermanRun B w t).prio := by
  change ((nbwToDPW B).run w t).val % (2 * B.numStates + 2) = (pitermanRun B w t).prio
  rw [nbwToDPW_run_val]
  exact packPiterman_mod (pitermanRun_bounded B w t).2.2.2

end

end Papers.arxiv_2307_05076
