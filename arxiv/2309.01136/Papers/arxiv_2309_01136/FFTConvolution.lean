module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Lingas, Mia Persson, "$(\min,+)$
   Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences",
   arXiv:2309.01136, https://arxiv.org/abs/2309.01136, DOI:
   https://doi.org/10.1016/j.tcs.2025.115158. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_01136/README.md.
-/

public import Papers.arxiv_2309_01136.Defs
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
public import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FFT Boolean Convolution and Extreme Witnesses (`arXiv:2309.01136`)

This module formalizes the Boolean convolution subroutines used in Sections 2–4 of Lingas and
Persson (`arXiv:2309.01136`):

* **Fact 2** (`\label{fac: 1}`, Fischer–Paterson 1974): `boolConvViaFFT` computes Boolean vector
  convolution via `Cslib.Query.fftMul` over `ℂ` in $O(n \log n)$ arithmetic queries.
* **Fact 3** (`\label{fac: minwitcon}`, Lingas–Persson 2018, Theorem 3.2):
  `minWitnessConvViaBlock` and `maxWitnessConvViaBlock` compute minimum and maximum witnesses
  for Boolean vector convolution in $\tilde{O}(n^{3/2})$ total operations, with unconditional
  FFT instantiations `minWitnessConvFFT` and `maxWitnessConvFFT`.

## Main definitions

* `UnitStep`, `UnitStep.doTick`, `foldFinM`, `foldFin`: unit-cost step signature and loop
  combinators in `FreeM`.
* `boolConvViaFFT`: FFT-based Boolean vector convolution in `FreeM (ArithQuery ℂ)`.
* `minWitnessConvViaBlock`, `maxWitnessConvViaBlock`, `minWitnessConvFFT`, `maxWitnessConvFFT`:
  $\sqrt{n}$-blocked extreme-witness Boolean convolution and its FFT instantiation.

## Main results

* `eval_boolConvViaFFT`, `countQueries_boolConvViaFFT_le`: correctness and $O(n \log n)$ query
  bound for Fact 2.
* `eval_minWitnessConvViaBlock`, `eval_maxWitnessConvViaBlock`,
  `cost_minWitnessConvViaBlock_le`, `cost_maxWitnessConvViaBlock_le`,
  `eval_minWitnessConvFFT`, `eval_maxWitnessConvFFT`,
  `cost_minWitnessConvFFT_le`, `cost_maxWitnessConvFFT_le`: correctness and $\tilde{O}(n^{3/2})$
  bounds for Fact 3.
-/

public section

namespace Papers.arxiv_2309_01136

open Cslib Cslib.FreeM Cslib.Query

/-! ### Elementary Unit-Cost Step Signature and Loop Helpers -/

/-- Query signature for charging elementary unit-cost RAM operations (array/matrix entry fills,
comparisons, scans, and min-updates) inside `FreeM`. -/
inductive UnitStep : Type → Type where
  /-- A single unit-cost elementary operation. -/
  | tick : UnitStep Unit

/-- Lift a single unit-cost step into `FreeM UnitStep Unit`. -/
abbrev UnitStep.doTick : FreeM UnitStep Unit :=
  FreeM.lift .tick

/-- Honest oracle for `UnitStep`. -/
@[expose] def UnitStep.honest : {ι : Type} → UnitStep ι → ι
  | _, .tick => ()

/-- Run a `FreeM Q` action for every `i : Fin m` sequentially, folding state `s : σ`. -/
def foldFinM {Q : Type → Type} {σ : Type} :
    (m : ℕ) → (Fin m → σ → FreeM Q σ) → σ → FreeM Q σ
  | 0, _, s => pure s
  | m + 1, step, s => do
    let s' ← step 0 s
    foldFinM m (fun i => step i.succ) s'

/-- Pure counterpart of `foldFinM`. -/
def foldFin {σ : Type} : (m : ℕ) → (Fin m → σ → σ) → σ → σ
  | 0, _, s => s
  | m + 1, step, s => foldFin m (fun i => step i.succ) (step 0 s)

/-- Base case of `foldFin`. -/
@[simp]
theorem foldFin_zero {σ : Type} (step : Fin 0 → σ → σ) (s : σ) :
    foldFin 0 step s = s := by rfl

/-- Inductive step of `foldFin`. -/
@[simp]
theorem foldFin_succ {σ : Type} {m : ℕ} (step : Fin (m + 1) → σ → σ) (s : σ) :
    foldFin (m + 1) step s = foldFin m (fun i => step i.succ) (step 0 s) := by rfl

/-- `foldFin` taking the entrywise minimum of `Option ℤ` values is at most the initial value. -/
theorem foldFin_min_le_init {m : ℕ} (g : Fin m → Option ℤ) (v : WithTop ℤ) :
    foldFin m (fun r cur => match g r with | none => cur | some x => min cur (WithTop.some x)) v ≤
      v := by
  induction m generalizing v with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [foldFin_succ]
    refine (ih (fun r => g r.succ) _).trans ?_
    cases g 0 with
    | none => exact le_rfl
    | some x => exact min_le_left _ _

/-- `foldFin` taking entrywise minima is at most any `some x` entry encountered. -/
theorem foldFin_min_le_of_some {m : ℕ} (g : Fin m → Option ℤ) (v : WithTop ℤ)
    {r : Fin m} {x : ℤ} (hr : g r = some x) :
    foldFin m (fun r cur => match g r with | none => cur | some x => min cur (WithTop.some x)) v ≤
      WithTop.some x := by
  induction m generalizing v with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    simp only [foldFin_succ]
    refine Fin.cases ?_ (fun r' hr' => ?_) r hr
    · intro h0
      refine (foldFin_min_le_init _ _).trans ?_
      rw [h0]
      exact min_le_right _ _
    · exact ih (fun r => g r.succ) _ hr'

/-- Lower-bound preservation for `foldFin` taking entrywise minima. -/
theorem le_foldFin_min {m : ℕ} (g : Fin m → Option ℤ) (v bound : WithTop ℤ)
    (hv : bound ≤ v) (hg : ∀ r x, g r = some x → bound ≤ WithTop.some x) :
    bound ≤ foldFin m
      (fun r cur => match g r with | none => cur | some x => min cur (WithTop.some x)) v := by
  induction m generalizing v with
  | zero => exact hv
  | succ m ih =>
    simp only [foldFin_succ]
    refine ih (fun r => g r.succ) _ ?_ (fun r => hg r.succ)
    cases h0 : g 0 with
    | none => exact hv
    | some x => exact le_min hv (hg 0 x h0)

/-- Nested `foldFin` taking entrywise minima is at most any `some x` entry encountered. -/
theorem foldFin2_min_le_of_some {m_a m_b : ℕ} (g : Fin m_a → Fin m_b → Option ℤ)
    (v : WithTop ℤ) {o : Fin m_a} {r : Fin m_b} {x : ℤ} (h : g o r = some x) :
    foldFin m_a (fun o v₁ => foldFin m_b (fun r v₂ =>
      match g o r with | none => v₂ | some y => min v₂ (WithTop.some y)) v₁) v ≤
      WithTop.some x := by
  induction m_a generalizing v with
  | zero => exact Fin.elim0 o
  | succ m_a ih =>
    simp only [foldFin_succ]
    refine Fin.cases ?_ (fun o' ho' => ?_) o h
    · intro h0
      have hdec : ∀ (p : ℕ) (h : Fin p → Fin m_b → Option ℤ) (u : WithTop ℤ),
          foldFin p (fun o v₁ => foldFin m_b (fun r v₂ =>
            match h o r with | none => v₂ | some y => min v₂ (WithTop.some y)) v₁) u ≤ u := by
        intro p
        induction p with
        | zero => intros; exact le_rfl
        | succ p ihp =>
          intro h u
          simp only [foldFin_succ]
          exact (ihp (fun o => h o.succ) _).trans (foldFin_min_le_init _ _)
      exact (hdec m_a (fun o => g o.succ) _).trans (foldFin_min_le_of_some (g 0) v h0)
    · exact ih (fun o => g o.succ) _ ho'

/-- Lower-bound preservation for nested `foldFin` taking entrywise minima. -/
theorem le_foldFin2_min {m_a m_b : ℕ} (g : Fin m_a → Fin m_b → Option ℤ)
    (v bound : WithTop ℤ) (hv : bound ≤ v)
    (hg : ∀ o r x, g o r = some x → bound ≤ WithTop.some x) :
    bound ≤ foldFin m_a (fun o v₁ => foldFin m_b (fun r v₂ =>
      match g o r with | none => v₂ | some y => min v₂ (WithTop.some y)) v₁) v := by
  induction m_a generalizing v with
  | zero => exact hv
  | succ m_a ih =>
    simp only [foldFin_succ]
    exact ih (fun o => g o.succ) _ (le_foldFin_min (g 0) v bound hv (hg 0)) (fun o => hg o.succ)

/-- Specification of `foldFin` computing the running minimum of `Option ℤ` values. -/
theorem foldFin_option_min_spec {m : ℕ} (f : Fin m → Option ℤ) (acc : Option ℤ) :
    (∀ x, foldFin m (fun t cur =>
        match f t with
        | none => cur
        | some w => match cur with | none => some w | some v => some (min v w)) acc = some x →
      acc = some x ∨ ∃ t, f t = some x) ∧
    (∀ y, acc = some y → ∃ x, foldFin m (fun t cur =>
        match f t with
        | none => cur
        | some w => match cur with | none => some w | some v => some (min v w)) acc = some x ∧
      x ≤ y) ∧
    (∀ t y, f t = some y → ∃ x, foldFin m (fun t cur =>
        match f t with
        | none => cur
        | some w => match cur with | none => some w | some v => some (min v w)) acc = some x ∧
      x ≤ y) := by
  induction m generalizing acc with
  | zero =>
    simp only [foldFin_zero]
    exact ⟨fun x hx => Or.inl hx, fun y hy => ⟨y, hy, le_rfl⟩, fun t => Fin.elim0 t⟩
  | succ m ih =>
    simp only [foldFin_succ]
    set acc' := match f 0 with
      | none => acc
      | some w => match acc with | none => some w | some v => some (min v w)
    obtain ⟨h1, h2, h3⟩ := ih (fun t => f t.succ) acc'
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases h1 x hx with ha' | ⟨t, ht⟩
      · dsimp only [acc'] at ha'
        cases hf0 : f 0 with
        | none => rw [hf0] at ha'; exact Or.inl ha'
        | some w =>
          rw [hf0] at ha'
          cases hacc : acc with
          | none =>
            rw [hacc] at ha'
            exact Or.inr ⟨0, by rw [hf0, Option.some.inj ha']⟩
          | some v =>
            rw [hacc] at ha'
            have hmin := Option.some.inj ha'
            rcases min_choice v w with hm | hm
            · rw [hm] at hmin; exact Or.inl (by rw [hmin])
            · rw [hm] at hmin; exact Or.inr ⟨0, by rw [hf0, hmin]⟩
      · exact Or.inr ⟨t.succ, ht⟩
    · intro y hy
      cases hf0 : f 0 with
      | none => exact h2 y (by simp [acc', hf0, hy])
      | some w =>
        obtain ⟨x, hx, hle⟩ := h2 (min y w) (by simp [acc', hf0, hy])
        exact ⟨x, hx, hle.trans (min_le_left _ _)⟩
    · intro t y ht
      refine Fin.cases ?_ (fun t' ht' => h3 t' y ht') t ht
      intro h0
      cases hacc : acc with
      | none => exact h2 y (by simp [acc', h0, hacc])
      | some v =>
        obtain ⟨x, hx, hle⟩ := h2 (min v y) (by simp [acc', h0, hacc])
        exact ⟨x, hx, hle.trans (min_le_right _ _)⟩

/-- `foldFin` computing the running maximum of natural-number-valued entries. -/
theorem foldFin_max_nat {m : ℕ} (f : Fin m → ℕ) (init : ℕ) :
    foldFin m (fun k cur => max cur (f k)) init = max init (Finset.univ.sup f) := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    simp only [foldFin_succ, ih, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    rw [max_assoc]
    rfl

/-- `foldFin` computing the running maximum of nonnegative `ℤ`-cast values from a nonnegative
initial accumulator `0 ≤ init`. -/
theorem foldFin_max_int_nat {m : ℕ} (f : Fin m → ℕ) {init : ℤ} (hinit : 0 ≤ init) :
    foldFin m (fun k (cur : ℤ) => max cur (f k : ℤ)) init =
      max init ((Finset.univ.sup f : ℕ) : ℤ) := by
  induction m generalizing init with
  | zero => simp [hinit]
  | succ m ih =>
    simp only [foldFin_succ, ih (fun k => f k.succ) (le_max_of_le_left hinit), Fin.univ_succ,
      Finset.sup_cons, Finset.sup_map, Nat.cast_max, max_assoc]
    rfl

/-- `foldFinM` evaluates to `foldFin`. -/
theorem eval_foldFinM {Q : Type → Type} {σ : Type} (oracle : {ι : Type} → Q ι → ι) :
    ∀ (m : ℕ) (step : Fin m → σ → FreeM Q σ) (g : Fin m → σ → σ)
      (_hstep : ∀ i s, (step i s).eval oracle = g i s) (s : σ),
      (foldFinM m step s).eval oracle = foldFin m g s
  | 0, _, _, _, s => rfl
  | m + 1, step, g, hstep, s => by
    simp only [foldFinM, foldFin, FreeM.eval_bind, hstep]
    exact eval_foldFinM oracle m (fun i => step i.succ) (fun i => g i.succ)
      (fun i => hstep i.succ) (g 0 s)

/-- Cost bound for `foldFinM` when every step costs at most `t`. -/
theorem cost_foldFinM_le {Q : Type → Type} {σ T : Type} [AddCommMonoid T] [PartialOrder T]
    [IsOrderedAddMonoid T] (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T) :
    ∀ (m : ℕ) (step : Fin m → σ → FreeM Q σ) (t : T)
      (_hstep : ∀ i s, (step i s).cost oracle weight ≤ t) (s : σ),
      (foldFinM m step s).cost oracle weight ≤ m • t
  | 0, _, _, _, _ => by simp [foldFinM]
  | m + 1, step, t, hstep, s => by
    rw [foldFinM, FreeM.cost_bind, succ_nsmul']
    exact add_le_add (hstep 0 s)
      (cost_foldFinM_le oracle weight m (fun i => step i.succ) t (fun i => hstep i.succ) _)

/-- Smallest index `i : Fin m` satisfying `p i = true`. -/
def firstSomeFin {m : ℕ} (p : Fin m → Bool) : Option (Fin m) :=
  (List.finRange m).find? p

private theorem foldFin_firstSome_map {α : Type} :
    ∀ (m : ℕ) (p : Fin m → Bool) (emb : Fin m → α) (acc : Option α),
      foldFin m (fun i cur => if cur.isNone && p i then some (emb i) else cur) acc =
        match acc with
        | some x => some x
        | none => (firstSomeFin p).map emb
  | 0, _, _, acc => by cases acc <;> rfl
  | m + 1, p, emb, some x => by
    simp only [foldFin_succ, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact foldFin_firstSome_map m (fun i => p i.succ) (fun i => emb i.succ) (some x)
  | m + 1, p, emb, none => by
    simp only [foldFin_succ, Option.isNone_none, Bool.true_and]
    by_cases hp : p 0 = true
    · simp only [hp, ↓reduceIte]
      rw [foldFin_firstSome_map m (fun i => p i.succ) (fun i => emb i.succ) (some (emb 0))]
      simp [firstSomeFin, List.finRange_succ, hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [foldFin_firstSome_map m (fun i => p i.succ) (fun i => emb i.succ) none]
      simp [firstSomeFin, List.finRange_succ, hp, List.find?_map, Function.comp_def]

/-- `foldFin` remembering the first index satisfying `p`. -/
theorem foldFin_firstSome {m : ℕ} (p : Fin m → Bool) (acc : Option (Fin m)) :
    foldFin m (fun i cur => if cur.isNone && p i then some i else cur) acc =
      match acc with
      | some j => some j
      | none => firstSomeFin p := by
  cases acc <;> simpa using foldFin_firstSome_map m p id _

/-- `firstSomeFin p = none` iff `p i = false` for all `i`. -/
theorem firstSomeFin_eq_none_iff {m : ℕ} (p : Fin m → Bool) :
    firstSomeFin p = none ↔ ∀ i : Fin m, p i = false := by
  simp [firstSomeFin, List.find?_eq_none]

/-- `firstSomeFin p = some i` implies `p i = true` and `i` is minimal. -/
theorem firstSomeFin_eq_some_spec {m : ℕ} {p : Fin m → Bool} {i : Fin m}
    (h : firstSomeFin p = some i) : p i = true ∧ ∀ j : Fin m, p j = true → i ≤ j := by
  have hpi : p i = true := List.find?_some h
  refine ⟨hpi, fun j hj => ?_⟩
  by_contra hlt
  push Not at hlt
  have hfalse : p j = false := by
    have := List.find?_eq_some_iff_getElem.mp h
    obtain ⟨_, idx, hidx, hget, hbefore⟩ := this
    have hidx_eq : idx = i.1 := by
      have : (List.finRange m)[idx] = ⟨idx, by simpa using hidx⟩ := List.getElem_finRange hidx
      rw [this] at hget
      exact congrArg Fin.val hget
    have hjlt : j.1 < idx := hidx_eq ▸ hlt
    have h1 := hbefore j.1 hjlt
    simpa [List.getElem_finRange (lt_trans hjlt hidx)] using h1
  rw [hj] at hfalse
  exact Bool.noConfusion hfalse

/-- Largest index `i : Fin m` satisfying `p i = true`, defined via `firstSomeFin` on `Fin.rev`. -/
def lastSomeFin {m : ℕ} (p : Fin m → Bool) : Option (Fin m) :=
  (firstSomeFin fun i => p i.rev).map Fin.rev

/-- `foldFin` scanning `Fin.rev` to find `lastSomeFin p`. -/
theorem foldFin_lastSome {m : ℕ} (p : Fin m → Bool) :
    foldFin m (fun i cur => if cur.isNone && p i.rev then some i.rev else cur) none =
      lastSomeFin p :=
  foldFin_firstSome_map m (fun i => p i.rev) Fin.rev none

/-- `lastSomeFin p = none` iff `p i = false` for all `i`. -/
theorem lastSomeFin_eq_none_iff {m : ℕ} (p : Fin m → Bool) :
    lastSomeFin p = none ↔ ∀ i : Fin m, p i = false := by
  simp only [lastSomeFin, Option.map_eq_none_iff, firstSomeFin_eq_none_iff]
  exact ⟨fun h i => by simpa using h i.rev, fun h i => h i.rev⟩

/-- `lastSomeFin p = some i` implies `p i = true` and `i` is maximal. -/
theorem lastSomeFin_eq_some_spec {m : ℕ} {p : Fin m → Bool} {i : Fin m}
    (h : lastSomeFin p = some i) : p i = true ∧ ∀ j : Fin m, p j = true → j ≤ i := by
  simp only [lastSomeFin, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨hpr, hmin⟩ := firstSomeFin_eq_some_spec hr
  refine ⟨hpr, fun j hj => ?_⟩
  have hle : r ≤ j.rev := hmin j.rev (by simpa using hj)
  have hrev := Fin.rev_le_rev.mpr hle
  simpa using hrev

/-! ### Fact 2: FFT Boolean Vector Convolution in $O(n \log n)$ -/

/-- FFT size exponent `k` for `n`-dimensional linear convolution: `2 ^ (k + 1) ≥ 2 * n - 1`
and `2 ^ (k + 1) ≤ 4 * n` for all `n ≥ 1`. -/
def fftConvExp (n : ℕ) : ℕ :=
  Nat.clog 2 (2 * n - 1) - 1

theorem two_pow_fftConvExp_ge {n : ℕ} (hn : 0 < n) : 2 * n - 1 ≤ 2 ^ (fftConvExp n + 1) := by
  dsimp only [fftConvExp]
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hclog : 1 ≤ Nat.clog 2 (2 * n - 1) :=
      Nat.clog_pos one_lt_two (by omega)
    rw [Nat.sub_add_cancel hclog]
    exact Nat.le_pow_clog one_lt_two _

theorem two_pow_fftConvExp_le {n : ℕ} (hn : 0 < n) : 2 ^ (fftConvExp n + 1) ≤ 4 * n := by
  dsimp only [fftConvExp]
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hclog : 1 ≤ Nat.clog 2 (2 * n - 1) :=
      Nat.clog_pos one_lt_two (by omega)
    rw [Nat.sub_add_cancel hclog]
    have hlt : 2 ^ (Nat.clog 2 (2 * n - 1) - 1) < 2 * n - 1 := by
      by_contra hge
      push Not at hge
      have hle := Nat.clog_le_of_le_pow hge
      omega
    have hmul : 2 ^ Nat.clog 2 (2 * n - 1) = 2 * 2 ^ (Nat.clog 2 (2 * n - 1) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hclog, pow_succ']
    omega

/-- Principal complex root of unity `ω = exp(π i / 2 ^ k)` satisfying `ω ^ (2 ^ k) = -1`. -/
noncomputable def complexRootPowTwo (k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (2 ^ k : ℂ))

theorem complexRootPowTwo_pow_eq_neg_one (k : ℕ) :
    (complexRootPowTwo k) ^ (2 ^ k) = -1 := by
  rw [complexRootPowTwo, ← Complex.exp_nat_mul]
  have hne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  have hmul : ((2 ^ k : ℕ) : ℂ) * (Real.pi * Complex.I / (2 ^ k : ℂ)) = Real.pi * Complex.I := by
    push_cast
    exact mul_div_cancel₀ _ hne
  rw [hmul, Complex.exp_pi_mul_I]

/-- Zero-pad an integer vector `p : Fin n → ℤ` to a complex vector of length `2 ^ (k + 1)`. -/
def padIntToComplex {n : ℕ} (k : ℕ) (p : Fin n → ℤ) : Fin (2 ^ (k + 1)) → ℂ :=
  fun i => if h : i.1 < n then (p ⟨i.1, h⟩ : ℂ) else 0

private theorem fin_sub_val {N : ℕ} [NeZero N] (a b : Fin N) :
    (a - b).1 = if b.1 ≤ a.1 then a.1 - b.1 else N + a.1 - b.1 := by
  have hadd : ((a - b).1 + b.1) % N = a.1 := by
    have h := congrArg Fin.val (sub_add_cancel a b)
    rw [Fin.val_add] at h
    exact h
  have ha : a.1 < N := a.2
  have hb : b.1 < N := b.2
  have hab : (a - b).1 < N := (a - b).2
  by_cases hsum : (a - b).1 + b.1 < N
  · rw [Nat.mod_eq_of_lt hsum] at hadd
    split_ifs <;> omega
  · have hlt2 : (a - b).1 + b.1 - N < N := by omega
    rw [Nat.mod_eq_sub_mod (not_lt.mp hsum), Nat.mod_eq_of_lt hlt2] at hadd
    split_ifs <;> omega

/-- **Fact 2 (integer arithmetic convolution)** (`\label{fac: 1}`, `main.tex:355-359`,
Fischer–Paterson 1974): arithmetic convolution of two `n`-dimensional integer vectors via
`Cslib.Query.fftMul` over `ℂ`. -/
noncomputable def arithConvViaFFT (n : ℕ) (p q : Fin n → ℤ) :
    FreeM (ArithQuery ℂ) (Fin (2 * n - 1) → ℂ) := do
  let k := fftConvExp n
  let res ← fftMul k (complexRootPowTwo k) ((2 ^ (k + 1) : ℂ)⁻¹)
    (padIntToComplex k p) (padIntToComplex k q)
  pure fun i => if h : i.1 < 2 ^ (k + 1) then res ⟨i.1, h⟩ else 0

/-- Exactness of `arithConvViaFFT` under `ArithQuery.honest` on `ℂ`: entry `i` equals
`((semiringConv p q i : ℤ) : ℂ)`. -/
theorem eval_arithConvViaFFT {n : ℕ} (p q : Fin n → ℤ) (i : Fin (2 * n - 1)) :
    (arithConvViaFFT n p q).eval ArithQuery.honest i = ((semiringConv p q i : ℤ) : ℂ) := by
  classical
  have hn : 0 < n := by have := i.2; omega
  have hi : i.1 < 2 ^ (fftConvExp n + 1) := lt_of_lt_of_le i.2 (two_pow_fftConvExp_ge hn)
  have hinv : ((2 ^ (fftConvExp n + 1) : ℂ)⁻¹) * (2 ^ (fftConvExp n + 1) : ℂ) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  simp only [arithConvViaFFT, FreeM.eval_bind, FreeM.eval_pure,
    eval_fftMul (complexRootPowTwo_pow_eq_neg_one (fftConvExp n)) hinv, hi, ↓reduceDIte]
  set N := 2 ^ (fftConvExp n + 1)
  have hN : 2 * n - 1 ≤ N := two_pow_fftConvExp_ge hn
  simp only [cyclicConv]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin N => j.1 < n)]
  have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬j.1 < n),
      padIntToComplex (fftConvExp n) p j *
        padIntToComplex (fftConvExp n) q (⟨i.1, hi⟩ - j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hnot := (Finset.mem_filter.mp hj).2
      simp [padIntToComplex, hnot]
  rw [htail, add_zero]
  have hre : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < n),
      padIntToComplex (fftConvExp n) p j *
        padIntToComplex (fftConvExp n) q (⟨i.1, hi⟩ - j) =
      ∑ l : Fin n,
        (if h : l.1 ≤ i.1 ∧ i.1 - l.1 < n then (p l : ℂ) * (q ⟨i.1 - l.1, h.2⟩ : ℂ) else 0) := by
    refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun l _ => ⟨⟨l.1, lt_of_lt_of_le l.2 (by omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
      (fun j hj => ?_)
    have hlt : j.1 < n := (Finset.mem_filter.mp hj).2
    let l : Fin n := ⟨j.1, hlt⟩
    change padIntToComplex (fftConvExp n) p j *
        padIntToComplex (fftConvExp n) q (⟨i.1, hi⟩ - j) =
      if h : l.1 ≤ i.1 ∧ i.1 - l.1 < n then (p l : ℂ) * (q ⟨i.1 - l.1, h.2⟩ : ℂ) else 0
    by_cases hle : j.1 ≤ i.1
    · have hsub_val : ((⟨i.1, hi⟩ - j : Fin N) : ℕ) = i.1 - j.1 := by
        rw [fin_sub_val]; simp [hle]
      by_cases hlt2 : i.1 - j.1 < n
      · simp [padIntToComplex, hlt, l, hle, hsub_val, hlt2]
      · simp [padIntToComplex, hlt, l, hle, hsub_val, hlt2]
    · have hsub_val : ((⟨i.1, hi⟩ - j : Fin N) : ℕ) = N + i.1 - j.1 := by
        rw [fin_sub_val]; simp [hle]
      have hge : ¬(N + i.1 - j.1 < n) := by omega
      simp [padIntToComplex, hlt, l, hle, hsub_val, hge]
  rw [hre, intCast_semiringConv]

/-- Query-count bound for `arithConvViaFFT`: at most `28 * n * (Nat.log 2 n + 2)` arithmetic
queries (i.e., $O(n \log n)$). -/
theorem countQueries_arithConvViaFFT_le (oracle : {ι : Type} → ArithQuery ℂ ι → ι)
    {n : ℕ} (hn : 0 < n) (p q : Fin n → ℤ) :
    (arithConvViaFFT n p q).countQueries oracle ≤ 28 * n * (Nat.log 2 n + 2) := by
  simp only [arithConvViaFFT, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have h1 := countQueries_fftMul_le oracle (fftConvExp n)
    (complexRootPowTwo (fftConvExp n)) ((2 ^ (fftConvExp n + 1) : ℂ)⁻¹)
    (padIntToComplex (fftConvExp n) p) (padIntToComplex (fftConvExp n) q)
  have hN : 2 ^ (fftConvExp n + 1) ≤ 4 * n := two_pow_fftConvExp_le hn
  have hlog : Nat.log 2 (2 ^ (fftConvExp n + 1)) ≤ Nat.log 2 n + 2 := by
    calc Nat.log 2 (2 ^ (fftConvExp n + 1)) ≤ Nat.log 2 (4 * n) := Nat.log_mono_right hN
      _ = Nat.log 2 (n * 2 * 2) := by ring_nf
      _ = Nat.log 2 n + 2 := by
        rw [Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two hn.ne']
  calc (fftMul (fftConvExp n) _ _ _ _).countQueries oracle
      ≤ 7 * 2 ^ (fftConvExp n + 1) * Nat.log 2 (2 ^ (fftConvExp n + 1)) := h1
    _ ≤ 7 * (4 * n) * (Nat.log 2 n + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 7 hN) hlog
    _ = 28 * n * (Nat.log 2 n + 2) := by ring

/-- **Fact 2 (Boolean convolution)** (`\label{fac: 1}`, `main.tex:359-362`, Fischer–Paterson 1974):
Boolean vector convolution reduced to `arithConvViaFFT` on `{0, 1}` indicator vectors. -/
noncomputable def boolConvViaFFT (n : ℕ) (a b : Fin n → Bool) :
    FreeM (ArithQuery ℂ) (Fin (2 * n - 1) → Bool) := do
  let res ← arithConvViaFFT n (fun l => if a l then 1 else 0) (fun l => if b l then 1 else 0)
  pure fun i => decide (res i ≠ 0)

/-- Correctness of `boolConvViaFFT` under the honest arithmetic oracle on `ℂ`. -/
theorem eval_boolConvViaFFT {n : ℕ} (a b : Fin n → Bool) :
    (boolConvViaFFT n a b).eval ArithQuery.honest = boolConv a b := by
  classical
  funext i
  simp only [boolConvViaFFT, FreeM.eval_bind, FreeM.eval_pure]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, eval_arithConvViaFFT, semiringConv_boolIndicator,
    Int.cast_natCast, Nat.cast_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff,
    boolConv_eq_true_iff]
  simp only [Finset.mem_univ, true_and]

/-- Query-count bound for `boolConvViaFFT`: at most `28 * n * (Nat.log 2 n + 2)` arithmetic
queries (i.e., $O(n \log n)$). -/
theorem countQueries_boolConvViaFFT_le (oracle : {ι : Type} → ArithQuery ℂ ι → ι)
    {n : ℕ} (hn : 0 < n) (a b : Fin n → Bool) :
    (boolConvViaFFT n a b).countQueries oracle ≤ 28 * n * (Nat.log 2 n + 2) := by
  simp only [boolConvViaFFT, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  exact countQueries_arithConvViaFFT_le oracle hn _ _

/-! ### Fact 3: Extreme-Witness Convolution in $\tilde{O}(n^{3/2})$ -/

/-- Default $\sqrt{n}$ block size `⌈√n⌉ = ⌊√(n - 1)⌋ + 1` (for `n ≥ 1`, `1 ≤ ℓ ≤ n`, `n ≤ ℓ^2`). -/
def sqrtBlockSize (n : ℕ) : ℕ :=
  Nat.sqrt (n - 1) + 1

/-- Number of blocks of size `ℓ` covering `n` elements (`(n - 1) / ℓ + 1` for `n ≥ 1`). -/
def blockCount (n ℓ : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) / ℓ + 1

/-- Characterization of `blockCount` for positive `n`. -/
theorem blockCount_of_pos {n ℓ : ℕ} (hn : 0 < n) : blockCount n ℓ = (n - 1) / ℓ + 1 := by
  simp [blockCount, hn.ne']

theorem sqrtBlockSize_pos (n : ℕ) : 0 < sqrtBlockSize n :=
  Nat.succ_pos _

theorem le_sqrtBlockSize_sq {n : ℕ} (hn : 0 < n) : n ≤ (sqrtBlockSize n) ^ 2 := by
  have h := Nat.lt_succ_sqrt (n - 1)
  rw [Nat.succ_eq_add_one] at h
  dsimp only [sqrtBlockSize]
  rw [sq]
  omega

theorem sqrtBlockSize_le_two_sqrt {n : ℕ} (hn : 0 < n) :
    (sqrtBlockSize n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have h1 : (Nat.sqrt (n - 1) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    have := Nat.sqrt_le (n - 1)
    exact_mod_cast (show Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n by omega)
  have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
    exact_mod_cast hn
  dsimp only [sqrtBlockSize]
  push_cast
  linarith

theorem blockCount_le_sqrtBlockSize {n : ℕ} (hn : 0 < n) :
    blockCount n (sqrtBlockSize n) ≤ sqrtBlockSize n := by
  simp only [blockCount, hn.ne', ↓reduceIte]
  have hlt : n - 1 < sqrtBlockSize n * sqrtBlockSize n := by
    have := Nat.lt_succ_sqrt (n - 1)
    dsimp only [sqrtBlockSize]
    exact this
  have hdiv : (n - 1) / sqrtBlockSize n < sqrtBlockSize n :=
    (Nat.div_lt_iff_lt_mul (sqrtBlockSize_pos n)).mpr hlt
  omega

theorem le_blockCount_mul {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) :
    n ≤ blockCount n ℓ * ℓ := by
  simp only [blockCount, hn.ne', ↓reduceIte]
  have h := Nat.lt_div_mul_add hℓ (a := n - 1)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Restrict a Boolean vector `a : Fin n → Bool` to block `i` of size `ℓ`. -/
def blockMaskVec {n ℓ : ℕ} (a : Fin n → Bool) (i : ℕ) : Fin n → Bool :=
  fun q => a q && decide (i * ℓ ≤ q.1 ∧ q.1 < (i + 1) * ℓ)

/-- Scan block `i` of size `ℓ` for the smallest index `q : Fin n` satisfying `p q = true`,
charging one `tick` per index in the block. -/
def scanBlockMinQ {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit) (ℓ i : ℕ)
    (p : Fin n → Bool) : FreeM Q (Option (Fin n)) := do
  let idx ← foldFinM ℓ
    (fun t cur => do
      tick
      pure (if cur.isNone && (if h : i * ℓ + t.1 < n then p ⟨i * ℓ + t.1, h⟩ else false)
        then some t else cur))
    none
  pure (idx.bind fun t => if h : i * ℓ + t.1 < n then some ⟨i * ℓ + t.1, h⟩ else none)

/-- Scan block `i` of size `ℓ` in reverse for the largest index `q : Fin n` satisfying
`p q = true`, charging one `tick` per index in the block. -/
def scanBlockMaxQ {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit) (ℓ i : ℕ)
    (p : Fin n → Bool) : FreeM Q (Option (Fin n)) := do
  let idx ← foldFinM ℓ
    (fun t cur => do
      tick
      pure (if cur.isNone &&
          (if h : i * ℓ + t.rev.1 < n then p ⟨i * ℓ + t.rev.1, h⟩ else false)
        then some t.rev else cur))
    none
  pure (idx.bind fun t => if h : i * ℓ + t.1 < n then some ⟨i * ℓ + t.1, h⟩ else none)

/-- Evaluation of `scanBlockMinQ`. -/
theorem eval_scanBlockMinQ {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (ℓ i : ℕ) (p : Fin n → Bool) :
    (scanBlockMinQ tick ℓ i p).eval oracle =
      (firstSomeFin fun t : Fin ℓ =>
        if h : i * ℓ + t.1 < n then p ⟨i * ℓ + t.1, h⟩ else false).bind
        (fun t => if h : i * ℓ + t.1 < n then some ⟨i * ℓ + t.1, h⟩ else none) := by
  simp only [scanBlockMinQ, FreeM.eval_bind, FreeM.eval_pure]
  rw [eval_foldFinM oracle ℓ _ _
    (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) none, foldFin_firstSome]

/-- Evaluation of `scanBlockMaxQ`. -/
theorem eval_scanBlockMaxQ {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (ℓ i : ℕ) (p : Fin n → Bool) :
    (scanBlockMaxQ tick ℓ i p).eval oracle =
      (lastSomeFin fun t : Fin ℓ =>
        if h : i * ℓ + t.1 < n then p ⟨i * ℓ + t.1, h⟩ else false).bind
        (fun t => if h : i * ℓ + t.1 < n then some ⟨i * ℓ + t.1, h⟩ else none) := by
  simp only [scanBlockMaxQ, FreeM.eval_bind, FreeM.eval_pure]
  rw [eval_foldFinM oracle ℓ _ _
    (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) none,
    foldFin_lastSome (fun t : Fin ℓ =>
      if h : i * ℓ + t.1 < n then p ⟨i * ℓ + t.1, h⟩ else false)]

/-- Cost bound for `scanBlockMinQ`. -/
theorem cost_scanBlockMinQ_le {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct : ℝ} (htick : tick.cost oracle weight ≤ ct)
    (ℓ i : ℕ) (p : Fin n → Bool) :
    (scanBlockMinQ tick ℓ i p).cost oracle weight ≤ (ℓ : ℝ) * ct := by
  simp only [scanBlockMinQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  refine (cost_foldFinM_le oracle weight ℓ _ ct (fun _ _ => ?_) none).trans
    (by simp [nsmul_eq_mul])
  simpa [FreeM.cost_bind, FreeM.cost_pure] using htick

/-- Cost bound for `scanBlockMaxQ`. -/
theorem cost_scanBlockMaxQ_le {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct : ℝ} (htick : tick.cost oracle weight ≤ ct)
    (ℓ i : ℕ) (p : Fin n → Bool) :
    (scanBlockMaxQ tick ℓ i p).cost oracle weight ≤ (ℓ : ℝ) * ct := by
  simp only [scanBlockMaxQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  refine (cost_foldFinM_le oracle weight ℓ _ ct (fun _ _ => ?_) none).trans
    (by simp [nsmul_eq_mul])
  simpa [FreeM.cost_bind, FreeM.cost_pure] using htick

/-- **Fact 3 (minimum witness)** (`\label{fac: minwitcon}`, Lingas–Persson 2018, Theorem 3.2):
$\sqrt{n}$-blocked minimum-witness Boolean vector convolution parameterized by a Boolean
convolution subroutine `bconv` and unit-step action `tick`. -/
def minWitnessConvViaBlock {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit)
    (bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool))
    (a b : Fin n → Bool) : FreeM Q (Fin (2 * n - 1) → Option (Fin n)) := do
  let ℓ := sqrtBlockSize n
  let g := blockCount n ℓ
  let d ← tabulate g fun i => bconv (blockMaskVec (ℓ := ℓ) a i.1) b
  tabulate (2 * n - 1) fun k => do
    let bi ← foldFinM g
      (fun i cur => do
        tick
        pure (if cur.isNone && d i k then some i else cur))
      none
    match bi with
    | none => pure none
    | some i =>
      scanBlockMinQ tick ℓ i.1 fun q =>
        if hq : q ∈ convIndexSet n k then a q && b (convMate hq) else false

/-- **Fact 3 (maximum witness)**: $\sqrt{n}$-blocked maximum-witness Boolean vector convolution. -/
def maxWitnessConvViaBlock {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit)
    (bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool))
    (a b : Fin n → Bool) : FreeM Q (Fin (2 * n - 1) → Option (Fin n)) := do
  let ℓ := sqrtBlockSize n
  let g := blockCount n ℓ
  let d ← tabulate g fun i => bconv (blockMaskVec (ℓ := ℓ) a i.1) b
  tabulate (2 * n - 1) fun k => do
    let bi ← foldFinM g
      (fun i cur => do
        tick
        pure (if cur.isNone && d i.rev k then some i.rev else cur))
      none
    match bi with
    | none => pure none
    | some i =>
      scanBlockMaxQ tick ℓ i.1 fun q =>
        if hq : q ∈ convIndexSet n k then a q && b (convMate hq) else false

/-- Correctness of `minWitnessConvViaBlock`. -/
theorem eval_minWitnessConvViaBlock {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool)}
    (hbconv : ∀ x y, (bconv x y).eval oracle = boolConv x y) (a b : Fin n → Bool) :
    IsMinConvWitnessVec a b ((minWitnessConvViaBlock tick bconv a b).eval oracle) := by
  intro k
  have hn : 0 < n := by have := k.2; omega
  set ℓ := sqrtBlockSize n
  set g := blockCount n ℓ
  have hℓ : 0 < ℓ := sqrtBlockSize_pos n
  have hcov : n ≤ g * ℓ := le_blockCount_mul hn hℓ
  have heval_k : (minWitnessConvViaBlock tick bconv a b).eval oracle k =
      match firstSomeFin (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k) with
      | none => none
      | some i =>
        (firstSomeFin fun t : Fin ℓ =>
          if h : i.1 * ℓ + t.1 < n then
            if hq : ⟨i.1 * ℓ + t.1, h⟩ ∈ convIndexSet n k then
              a ⟨i.1 * ℓ + t.1, h⟩ && b (convMate hq)
            else false
          else false).bind
          (fun t => if h : i.1 * ℓ + t.1 < n then some ⟨i.1 * ℓ + t.1, h⟩ else none) := by
    simp only [minWitnessConvViaBlock, FreeM.eval_bind, eval_tabulate, hbconv]
    rw [eval_foldFinM oracle g _ _
      (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) none, foldFin_firstSome]
    cases firstSomeFin (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k) with
    | none => rfl
    | some i => exact eval_scanBlockMinQ oracle tick ℓ i.1 _
  rw [heval_k]
  constructor
  · constructor
    · intro hnone l hlwit
      obtain ⟨hl, hal, hbl⟩ := hlwit
      let bi : Fin g := ⟨l.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le l.2 hcov)⟩
      have hbi_hit : boolConv (blockMaskVec (ℓ := ℓ) a bi.1) b k = true := by
        rw [boolConv_eq_true_iff]
        refine ⟨l, hl, ?_, hbl⟩
        simp only [blockMaskVec, hal, Bool.true_and, decide_eq_true_eq, bi]
        exact ⟨Nat.div_mul_le_self l.1 ℓ, by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_div_mul_add hℓ⟩
      cases hf : firstSomeFin (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k) with
      | none =>
        have hfalse := (firstSomeFin_eq_none_iff _).mp hf bi
        rw [hbi_hit] at hfalse; exact Bool.noConfusion hfalse
      | some i =>
        rw [hf] at hnone
        dsimp only at hnone
        obtain ⟨hdi, _⟩ := firstSomeFin_eq_some_spec hf
        rw [boolConv_eq_true_iff] at hdi
        obtain ⟨q, hq, hqa, hqb⟩ := hdi
        simp only [blockMaskVec, Bool.and_eq_true, decide_eq_true_eq] at hqa
        have hqa1 : i.1 * ℓ ≤ q.1 := hqa.2.1
        have hqa2 : q.1 < i.1 * ℓ + ℓ := by simpa [Nat.add_mul] using hqa.2.2
        let t : Fin ℓ := ⟨q.1 - i.1 * ℓ, by omega⟩
        have hidx : i.1 * ℓ + t.1 = q.1 := by dsimp only [t]; omega
        have hpt : (if h : i.1 * ℓ + t.1 < n then
            if hq' : ⟨i.1 * ℓ + t.1, h⟩ ∈ convIndexSet n k then
              a ⟨i.1 * ℓ + t.1, h⟩ && b (convMate hq')
            else false
          else false) = true := by
          have hlt' : i.1 * ℓ + t.1 < n := hidx ▸ q.2
          have hfin : (⟨i.1 * ℓ + t.1, hlt'⟩ : Fin n) = q := Fin.ext hidx
          simp [hlt', hfin, hq, hqa.1, hqb]
        cases hft : firstSomeFin (fun t : Fin ℓ =>
            if h : i.1 * ℓ + t.1 < n then
              if hq' : ⟨i.1 * ℓ + t.1, h⟩ ∈ convIndexSet n k then
                a ⟨i.1 * ℓ + t.1, h⟩ && b (convMate hq')
              else false
            else false) with
        | none =>
          have := (firstSomeFin_eq_none_iff _).mp hft t
          rw [hpt] at this; exact Bool.noConfusion this
        | some t₀ =>
          rw [hft, Option.bind_some] at hnone
          obtain ⟨ht₀, _⟩ := firstSomeFin_eq_some_spec hft
          by_cases hlt₀ : i.1 * ℓ + t₀.1 < n
          · simp [hlt₀] at hnone
          · simp [hlt₀] at ht₀
    · intro hno
      have hfalse : ∀ i : Fin g, boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k = false := by
        intro i
        rw [Bool.eq_false_iff]
        simp only [ne_eq, boolConv_eq_true_iff]
        rintro ⟨l, hl, hal, hbl⟩
        simp only [blockMaskVec, Bool.and_eq_true] at hal
        exact hno l ⟨hl, hal.1, hbl⟩
      rw [(firstSomeFin_eq_none_iff _).mpr hfalse]
  · intro l hsome
    cases hf : firstSomeFin (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k) with
    | none => rw [hf] at hsome; cases hsome
    | some i =>
      rw [hf] at hsome
      dsimp only at hsome
      obtain ⟨hdi, hmin_i⟩ := firstSomeFin_eq_some_spec hf
      simp only [Option.bind_eq_some_iff] at hsome
      obtain ⟨t, hft, htsome⟩ := hsome
      obtain ⟨hpt, hmin_t⟩ := firstSomeFin_eq_some_spec hft
      by_cases hlt : i.1 * ℓ + t.1 < n
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at htsome
        subst htsome
        simp only [hlt, ↓reduceDIte] at hpt
        by_cases hq : (⟨i.1 * ℓ + t.1, hlt⟩ : Fin n) ∈ convIndexSet n k
        · simp only [hq, ↓reduceDIte, Bool.and_eq_true] at hpt
          refine ⟨⟨hq, hpt.1, hpt.2⟩, fun l' hl' => ?_⟩
          obtain ⟨hl'm, hal', hbl'⟩ := hl'
          let bi' : Fin g :=
            ⟨l'.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le l'.2 hcov)⟩
          have hbi'_hit : boolConv (blockMaskVec (ℓ := ℓ) a bi'.1) b k = true := by
            rw [boolConv_eq_true_iff]
            refine ⟨l', hl'm, ?_, hbl'⟩
            simp only [blockMaskVec, hal', Bool.true_and, decide_eq_true_eq, bi']
            exact ⟨Nat.div_mul_le_self l'.1 ℓ, by
              rw [Nat.add_mul, Nat.one_mul]
              exact Nat.lt_div_mul_add hℓ⟩
          have hile : i ≤ bi' := hmin_i bi' hbi'_hit
          rcases eq_or_lt_of_le hile with heq | hlti
          · have hbi_eq : l'.1 / ℓ = i.1 := congrArg Fin.val heq.symm
            have hge : i.1 * ℓ ≤ l'.1 := hbi_eq ▸ Nat.div_mul_le_self l'.1 ℓ
            have hltb : l'.1 < i.1 * ℓ + ℓ := by
              simpa [hbi_eq] using Nat.lt_div_mul_add hℓ (a := l'.1)
            let t' : Fin ℓ := ⟨l'.1 - i.1 * ℓ, by omega⟩
            have hidx' : i.1 * ℓ + t'.1 = l'.1 := by dsimp only [t']; omega
            have hpt' : (if h : i.1 * ℓ + t'.1 < n then
                if hq' : ⟨i.1 * ℓ + t'.1, h⟩ ∈ convIndexSet n k then
                  a ⟨i.1 * ℓ + t'.1, h⟩ && b (convMate hq')
                else false
              else false) = true := by
              have hlt'' : i.1 * ℓ + t'.1 < n := hidx' ▸ l'.2
              have hfin : (⟨i.1 * ℓ + t'.1, hlt''⟩ : Fin n) = l' := Fin.ext hidx'
              simp [hlt'', hfin, hl'm, hal', hbl']
            have htle : t ≤ t' := hmin_t t' hpt'
            simp only [Fin.le_def] at htle ⊢
            dsimp only [t'] at htle
            omega
          · have : i.1 + 1 ≤ bi'.1 := hlti
            have h1 : (i.1 + 1) * ℓ ≤ l'.1 :=
              le_trans (Nat.mul_le_mul_right ℓ this) (Nat.div_mul_le_self l'.1 ℓ)
            simp only [Fin.le_def]
            have : t.1 < ℓ := t.2
            nlinarith
        · simp [hq] at hpt
      · simp [hlt] at htsome

/-- Correctness of `maxWitnessConvViaBlock`. -/
theorem eval_maxWitnessConvViaBlock {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool)}
    (hbconv : ∀ x y, (bconv x y).eval oracle = boolConv x y) (a b : Fin n → Bool) :
    IsMaxConvWitnessVec a b ((maxWitnessConvViaBlock tick bconv a b).eval oracle) := by
  intro k
  have hn : 0 < n := by have := k.2; omega
  set ℓ := sqrtBlockSize n
  set g := blockCount n ℓ
  have hℓ : 0 < ℓ := sqrtBlockSize_pos n
  have hcov : n ≤ g * ℓ := le_blockCount_mul hn hℓ
  have heval_k : (maxWitnessConvViaBlock tick bconv a b).eval oracle k =
      match lastSomeFin (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k) with
      | none => none
      | some i =>
        (lastSomeFin fun t : Fin ℓ =>
          if h : i.1 * ℓ + t.1 < n then
            if hq : ⟨i.1 * ℓ + t.1, h⟩ ∈ convIndexSet n k then
              a ⟨i.1 * ℓ + t.1, h⟩ && b (convMate hq)
            else false
          else false).bind
          (fun t => if h : i.1 * ℓ + t.1 < n then some ⟨i.1 * ℓ + t.1, h⟩ else none) := by
    simp only [maxWitnessConvViaBlock, FreeM.eval_bind, eval_tabulate, hbconv]
    rw [eval_foldFinM oracle g _ _
      (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) none,
      foldFin_lastSome (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k)]
    cases lastSomeFin (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k) with
    | none => rfl
    | some i => exact eval_scanBlockMaxQ oracle tick ℓ i.1 _
  rw [heval_k]
  constructor
  · constructor
    · intro hnone l hlwit
      obtain ⟨hl, hal, hbl⟩ := hlwit
      let bi : Fin g := ⟨l.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le l.2 hcov)⟩
      have hbi_hit : boolConv (blockMaskVec (ℓ := ℓ) a bi.1) b k = true := by
        rw [boolConv_eq_true_iff]
        refine ⟨l, hl, ?_, hbl⟩
        simp only [blockMaskVec, hal, Bool.true_and, decide_eq_true_eq, bi]
        exact ⟨Nat.div_mul_le_self l.1 ℓ, by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_div_mul_add hℓ⟩
      cases hf : lastSomeFin (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k) with
      | none =>
        have hfalse := (lastSomeFin_eq_none_iff _).mp hf bi
        rw [hbi_hit] at hfalse; exact Bool.noConfusion hfalse
      | some i =>
        rw [hf] at hnone
        dsimp only at hnone
        obtain ⟨hdi, _⟩ := lastSomeFin_eq_some_spec hf
        rw [boolConv_eq_true_iff] at hdi
        obtain ⟨q, hq, hqa, hqb⟩ := hdi
        simp only [blockMaskVec, Bool.and_eq_true, decide_eq_true_eq] at hqa
        have hqa1 : i.1 * ℓ ≤ q.1 := hqa.2.1
        have hqa2 : q.1 < i.1 * ℓ + ℓ := by simpa [Nat.add_mul] using hqa.2.2
        let t : Fin ℓ := ⟨q.1 - i.1 * ℓ, by omega⟩
        have hidx : i.1 * ℓ + t.1 = q.1 := by dsimp only [t]; omega
        have hpt : (if h : i.1 * ℓ + t.1 < n then
            if hq' : ⟨i.1 * ℓ + t.1, h⟩ ∈ convIndexSet n k then
              a ⟨i.1 * ℓ + t.1, h⟩ && b (convMate hq')
            else false
          else false) = true := by
          have hlt' : i.1 * ℓ + t.1 < n := hidx ▸ q.2
          have hfin : (⟨i.1 * ℓ + t.1, hlt'⟩ : Fin n) = q := Fin.ext hidx
          simp [hlt', hfin, hq, hqa.1, hqb]
        cases hft : lastSomeFin (fun t : Fin ℓ =>
            if h : i.1 * ℓ + t.1 < n then
              if hq' : ⟨i.1 * ℓ + t.1, h⟩ ∈ convIndexSet n k then
                a ⟨i.1 * ℓ + t.1, h⟩ && b (convMate hq')
              else false
            else false) with
        | none =>
          have := (lastSomeFin_eq_none_iff _).mp hft t
          rw [hpt] at this; exact Bool.noConfusion this
        | some t₀ =>
          rw [hft, Option.bind_some] at hnone
          obtain ⟨ht₀, _⟩ := lastSomeFin_eq_some_spec hft
          by_cases hlt₀ : i.1 * ℓ + t₀.1 < n
          · simp [hlt₀] at hnone
          · simp [hlt₀] at ht₀
    · intro hno
      have hfalse : ∀ i : Fin g, boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k = false := by
        intro i
        rw [Bool.eq_false_iff]
        simp only [ne_eq, boolConv_eq_true_iff]
        rintro ⟨l, hl, hal, hbl⟩
        simp only [blockMaskVec, Bool.and_eq_true] at hal
        exact hno l ⟨hl, hal.1, hbl⟩
      rw [(lastSomeFin_eq_none_iff _).mpr hfalse]
  · intro l hsome
    cases hf : lastSomeFin (fun i : Fin g => boolConv (blockMaskVec (ℓ := ℓ) a i.1) b k) with
    | none => rw [hf] at hsome; cases hsome
    | some i =>
      rw [hf] at hsome
      dsimp only at hsome
      obtain ⟨hdi, hmax_i⟩ := lastSomeFin_eq_some_spec hf
      simp only [Option.bind_eq_some_iff] at hsome
      obtain ⟨t, hft, htsome⟩ := hsome
      obtain ⟨hpt, hmax_t⟩ := lastSomeFin_eq_some_spec hft
      by_cases hlt : i.1 * ℓ + t.1 < n
      · simp only [hlt, ↓reduceDIte, Option.some.injEq] at htsome
        subst htsome
        simp only [hlt, ↓reduceDIte] at hpt
        by_cases hq : (⟨i.1 * ℓ + t.1, hlt⟩ : Fin n) ∈ convIndexSet n k
        · simp only [hq, ↓reduceDIte, Bool.and_eq_true] at hpt
          refine ⟨⟨hq, hpt.1, hpt.2⟩, fun l' hl' => ?_⟩
          obtain ⟨hl'm, hal', hbl'⟩ := hl'
          let bi' : Fin g :=
            ⟨l'.1 / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le l'.2 hcov)⟩
          have hbi'_hit : boolConv (blockMaskVec (ℓ := ℓ) a bi'.1) b k = true := by
            rw [boolConv_eq_true_iff]
            refine ⟨l', hl'm, ?_, hbl'⟩
            simp only [blockMaskVec, hal', Bool.true_and, decide_eq_true_eq, bi']
            exact ⟨Nat.div_mul_le_self l'.1 ℓ, by
              rw [Nat.add_mul, Nat.one_mul]
              exact Nat.lt_div_mul_add hℓ⟩
          have hile : bi' ≤ i := hmax_i bi' hbi'_hit
          rcases eq_or_lt_of_le hile with heq | hlti
          · have hbi_eq : l'.1 / ℓ = i.1 := congrArg Fin.val heq
            have hge : i.1 * ℓ ≤ l'.1 := hbi_eq ▸ Nat.div_mul_le_self l'.1 ℓ
            have hltb : l'.1 < i.1 * ℓ + ℓ := by
              simpa [hbi_eq] using Nat.lt_div_mul_add hℓ (a := l'.1)
            let t' : Fin ℓ := ⟨l'.1 - i.1 * ℓ, by omega⟩
            have hidx' : i.1 * ℓ + t'.1 = l'.1 := by dsimp only [t']; omega
            have hpt' : (if h : i.1 * ℓ + t'.1 < n then
                if hq' : ⟨i.1 * ℓ + t'.1, h⟩ ∈ convIndexSet n k then
                  a ⟨i.1 * ℓ + t'.1, h⟩ && b (convMate hq')
                else false
              else false) = true := by
              have hlt'' : i.1 * ℓ + t'.1 < n := hidx' ▸ l'.2
              have hfin : (⟨i.1 * ℓ + t'.1, hlt''⟩ : Fin n) = l' := Fin.ext hidx'
              simp [hlt'', hfin, hl'm, hal', hbl']
            have htle : t' ≤ t := hmax_t t' hpt'
            simp only [Fin.le_def] at htle ⊢
            dsimp only [t'] at htle
            omega
          · have h1 : bi'.1 + 1 ≤ i.1 := hlti
            have h2 : l'.1 < (bi'.1 + 1) * ℓ := by
              rw [Nat.add_mul, Nat.one_mul]
              exact Nat.lt_div_mul_add hℓ
            have h3 : (bi'.1 + 1) * ℓ ≤ i.1 * ℓ := Nat.mul_le_mul_right ℓ h1
            simp only [Fin.le_def]
            omega
        · simp [hq] at hpt
      · simp [hlt] at htsome

/-- Cost bound for `minWitnessConvViaBlock`: at most `g` calls to `bconv` plus
`(2 * n - 1) * (g + ℓ)` ticks, bounded by `2 * √n * τ + 8 * ct * n^(3/2)`. -/
theorem cost_minWitnessConvViaBlock_le {Q : Type → Type} {n : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (hct : 0 ≤ ct) (hτ : 0 ≤ τ)
    (htick : tick.cost oracle weight ≤ ct)
    {bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool)}
    (hbconv : ∀ x y, (bconv x y).cost oracle weight ≤ τ) (a b : Fin n → Bool) :
    (minWitnessConvViaBlock tick bconv a b).cost oracle weight ≤
      2 * Real.sqrt (n : ℝ) * τ + 8 * ct * (n : ℝ) ^ (3 / 2 : ℝ) := by
  set ℓ := sqrtBlockSize n
  set g := blockCount n ℓ
  have hℓ_le : (ℓ : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := sqrtBlockSize_le_two_sqrt hn
  have hg_le : (g : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
    (Nat.cast_le.mpr (blockCount_le_sqrtBlockSize hn)).trans hℓ_le
  rw [minWitnessConvViaBlock, FreeM.cost_bind, cost_tabulate, cost_tabulate]
  have hpart1 : ∑ i : Fin g, (bconv (blockMaskVec (ℓ := ℓ) a i.1) b).cost oracle weight ≤
      (g : ℝ) * τ := by
    calc ∑ i : Fin g, (bconv (blockMaskVec (ℓ := ℓ) a i.1) b).cost oracle weight
        ≤ ∑ _i : Fin g, τ := Finset.sum_le_sum fun i _ => hbconv _ _
      _ = (g : ℝ) * τ := by simp
  have hpart2 : ∑ k : Fin (2 * n - 1),
      (do
        let bi ← foldFinM g
          (fun i (cur : Option (Fin g)) => do
            tick
            pure (if cur.isNone && ((tabulate g fun i =>
              bconv (blockMaskVec (ℓ := ℓ) a i.1) b).eval oracle i k) then some i else cur))
          none
        match bi with
        | none => pure none
        | some i => scanBlockMinQ tick ℓ i.1 fun q =>
            if hq : q ∈ convIndexSet n k then a q && b (convMate hq)
            else false).cost oracle weight ≤
      ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct) := by
    have hstep : ∀ k : Fin (2 * n - 1),
        (do
          let bi ← foldFinM g
            (fun i (cur : Option (Fin g)) => do
              tick
              pure (if cur.isNone && ((tabulate g fun i =>
                bconv (blockMaskVec (ℓ := ℓ) a i.1) b).eval oracle i k) then some i else cur))
            none
          match bi with
          | none => pure none
          | some i => scanBlockMinQ tick ℓ i.1 fun q =>
              if hq : q ∈ convIndexSet n k then a q && b (convMate hq)
              else false).cost oracle weight ≤
          ((g : ℝ) + (ℓ : ℝ)) * ct := by
      intro k
      rw [FreeM.cost_bind]
      let fstep : Fin g → Option (Fin g) → FreeM Q (Option (Fin g)) :=
        fun i cur => do
          tick
          pure (if cur.isNone && ((tabulate g fun i =>
            bconv (blockMaskVec (ℓ := ℓ) a i.1) b).eval oracle i k) then some i else cur)
      let pscan : Fin n → Bool := fun q =>
        if hq : q ∈ convIndexSet n k then a q && b (convMate hq) else false
      have hfold : (foldFinM g fstep none).cost oracle weight ≤ (g : ℝ) * ct := by
        refine (cost_foldFinM_le oracle weight g fstep ct (fun _ _ => ?_) none).trans
          (by simp [nsmul_eq_mul])
        simpa [fstep, FreeM.cost_bind, FreeM.cost_pure] using htick
      have hmatch : (match (foldFinM g fstep none).eval oracle with
          | none => pure none
          | some i => scanBlockMinQ tick ℓ i.1 pscan).cost oracle weight ≤ (ℓ : ℝ) * ct := by
        cases (foldFinM g fstep none).eval oracle with
        | none => simp only [FreeM.cost_pure]; positivity
        | some i => exact cost_scanBlockMinQ_le oracle weight tick htick ℓ i.1 pscan
      linarith
    calc _ ≤ ∑ _k : Fin (2 * n - 1), (((g : ℝ) + (ℓ : ℝ)) * ct) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct) := by simp
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have hsqrt_mul : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  have hgl : ((g : ℝ) + (ℓ : ℝ)) * ct ≤ 4 * Real.sqrt (n : ℝ) * ct := by
    have : (g : ℝ) + (ℓ : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
    nlinarith
  have hterm2 : ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct) ≤
      8 * ct * (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct)
        ≤ (2 * (n : ℝ)) * (4 * Real.sqrt (n : ℝ) * ct) :=
          mul_le_mul h2n hgl (by positivity) (by positivity)
      _ = 8 * ct * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 8 * ct * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hsqrt_mul]
  have hterm1 : (g : ℝ) * τ ≤ 2 * Real.sqrt (n : ℝ) * τ :=
    mul_le_mul_of_nonneg_right hg_le hτ
  linarith

/-- Cost bound for `maxWitnessConvViaBlock`. -/
theorem cost_maxWitnessConvViaBlock_le {Q : Type → Type} {n : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (hct : 0 ≤ ct) (hτ : 0 ≤ τ)
    (htick : tick.cost oracle weight ≤ ct)
    {bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool)}
    (hbconv : ∀ x y, (bconv x y).cost oracle weight ≤ τ) (a b : Fin n → Bool) :
    (maxWitnessConvViaBlock tick bconv a b).cost oracle weight ≤
      2 * Real.sqrt (n : ℝ) * τ + 8 * ct * (n : ℝ) ^ (3 / 2 : ℝ) := by
  set ℓ := sqrtBlockSize n
  set g := blockCount n ℓ
  have hℓ_le : (ℓ : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := sqrtBlockSize_le_two_sqrt hn
  have hg_le : (g : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
    (Nat.cast_le.mpr (blockCount_le_sqrtBlockSize hn)).trans hℓ_le
  rw [maxWitnessConvViaBlock, FreeM.cost_bind, cost_tabulate, cost_tabulate]
  have hpart1 : ∑ i : Fin g, (bconv (blockMaskVec (ℓ := ℓ) a i.1) b).cost oracle weight ≤
      (g : ℝ) * τ := by
    calc ∑ i : Fin g, (bconv (blockMaskVec (ℓ := ℓ) a i.1) b).cost oracle weight
        ≤ ∑ _i : Fin g, τ := Finset.sum_le_sum fun i _ => hbconv _ _
      _ = (g : ℝ) * τ := by simp
  have hpart2 : ∑ k : Fin (2 * n - 1),
      (do
        let bi ← foldFinM g
          (fun i (cur : Option (Fin g)) => do
            tick
            pure (if cur.isNone && ((tabulate g fun i =>
              bconv (blockMaskVec (ℓ := ℓ) a i.1) b).eval oracle i.rev k) then some i.rev else cur))
          none
        match bi with
        | none => pure none
        | some i => scanBlockMaxQ tick ℓ i.1 fun q =>
            if hq : q ∈ convIndexSet n k then a q && b (convMate hq)
            else false).cost oracle weight ≤
      ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct) := by
    have hstep : ∀ k : Fin (2 * n - 1),
        (do
          let bi ← foldFinM g
            (fun i (cur : Option (Fin g)) => do
              tick
              pure (if cur.isNone && ((tabulate g fun i =>
                bconv (blockMaskVec (ℓ := ℓ) a i.1) b).eval oracle i.rev k)
                then some i.rev else cur))
            none
          match bi with
          | none => pure none
          | some i => scanBlockMaxQ tick ℓ i.1 fun q =>
              if hq : q ∈ convIndexSet n k then a q && b (convMate hq)
              else false).cost oracle weight ≤
          ((g : ℝ) + (ℓ : ℝ)) * ct := by
      intro k
      rw [FreeM.cost_bind]
      let fstep : Fin g → Option (Fin g) → FreeM Q (Option (Fin g)) :=
        fun i cur => do
          tick
          pure (if cur.isNone && ((tabulate g fun i =>
            bconv (blockMaskVec (ℓ := ℓ) a i.1) b).eval oracle i.rev k)
            then some i.rev else cur)
      let pscan : Fin n → Bool := fun q =>
        if hq : q ∈ convIndexSet n k then a q && b (convMate hq) else false
      have hfold : (foldFinM g fstep none).cost oracle weight ≤ (g : ℝ) * ct := by
        refine (cost_foldFinM_le oracle weight g fstep ct (fun _ _ => ?_) none).trans
          (by simp [nsmul_eq_mul])
        simpa [fstep, FreeM.cost_bind, FreeM.cost_pure] using htick
      have hmatch : (match (foldFinM g fstep none).eval oracle with
          | none => pure none
          | some i => scanBlockMaxQ tick ℓ i.1 pscan).cost oracle weight ≤ (ℓ : ℝ) * ct := by
        cases (foldFinM g fstep none).eval oracle with
        | none => simp only [FreeM.cost_pure]; positivity
        | some i => exact cost_scanBlockMaxQ_le oracle weight tick htick ℓ i.1 pscan
      linarith
    calc _ ≤ ∑ _k : Fin (2 * n - 1), (((g : ℝ) + (ℓ : ℝ)) * ct) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct) := by simp
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have hsqrt_mul : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  have hgl : ((g : ℝ) + (ℓ : ℝ)) * ct ≤ 4 * Real.sqrt (n : ℝ) * ct := by
    have : (g : ℝ) + (ℓ : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
    nlinarith
  have hterm2 : ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct) ≤
      8 * ct * (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct)
        ≤ (2 * (n : ℝ)) * (4 * Real.sqrt (n : ℝ) * ct) :=
          mul_le_mul h2n hgl (by positivity) (by positivity)
      _ = 8 * ct * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 8 * ct * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hsqrt_mul]
  have hterm1 : (g : ℝ) * τ ≤ 2 * Real.sqrt (n : ℝ) * τ :=
    mul_le_mul_of_nonneg_right hg_le hτ
  linarith

/-- Unconditional FFT-backed minimum-witness Boolean convolution in
`FreeM (SumQuery UnitStep (ArithQuery ℂ))`. -/
noncomputable def minWitnessConvFFT {n : ℕ} (a b : Fin n → Bool) :
    FreeM (SumQuery UnitStep (ArithQuery ℂ)) (Fin (2 * n - 1) → Option (Fin n)) :=
  minWitnessConvViaBlock (SumQuery.liftInl .tick)
    (fun x y => (boolConvViaFFT n x y).liftM fun q => SumQuery.liftInr q) a b

/-- Unconditional FFT-backed maximum-witness Boolean convolution in
`FreeM (SumQuery UnitStep (ArithQuery ℂ))`. -/
noncomputable def maxWitnessConvFFT {n : ℕ} (a b : Fin n → Bool) :
    FreeM (SumQuery UnitStep (ArithQuery ℂ)) (Fin (2 * n - 1) → Option (Fin n)) :=
  maxWitnessConvViaBlock (SumQuery.liftInl .tick)
    (fun x y => (boolConvViaFFT n x y).liftM fun q => SumQuery.liftInr q) a b

/-- Honest oracle for `SumQuery UnitStep (ArithQuery ℂ)`. -/
def honestUnitArith : {ι : Type} → SumQuery UnitStep (ArithQuery ℂ) ι → ι :=
  SumQuery.combine UnitStep.honest ArithQuery.honest

private theorem eval_liftInr_liftM {F G : Type → Type} {α : Type}
    (o₁ : {ι : Type} → F ι → ι) (o₂ : {ι : Type} → G ι → ι) (p : FreeM G α) :
    (p.liftM fun q => SumQuery.liftInr (F := F) q).eval (SumQuery.combine o₁ o₂) =
      p.eval o₂ := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    change (SumQuery.liftInr op >>= fun x =>
        (cont x).liftM fun q => SumQuery.liftInr (F := F) q).eval (SumQuery.combine o₁ o₂) = _
    rw [FreeM.eval_bind, FreeM.eval_lift, SumQuery.combine_inr, ih]
    rfl

private theorem cost_liftInr_liftM_one {F G : Type → Type} {α : Type}
    (o₁ : {ι : Type} → F ι → ι) (o₂ : {ι : Type} → G ι → ι) (p : FreeM G α) :
    (p.liftM fun q => SumQuery.liftInr (F := F) q).cost (SumQuery.combine o₁ o₂)
      (fun _ => (1 : ℝ)) = (p.countQueries o₂ : ℝ) := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    change (SumQuery.liftInr op >>= fun x =>
        (cont x).liftM fun q => SumQuery.liftInr (F := F) q).cost (SumQuery.combine o₁ o₂)
        (fun _ => (1 : ℝ)) = _
    rw [FreeM.cost_bind, FreeM.cost_lift, FreeM.eval_lift, SumQuery.combine_inr, ih]
    simp only [FreeM.bind_eq_bind, FreeM.countQueries_liftBind, Nat.cast_add, Nat.cast_one]

/-- Evaluation of an `ArithQuery ℂ` program lifted into `SumQuery UnitStep (ArithQuery ℂ)` under
`honestUnitArith`. -/
theorem eval_liftInr_honestUnitArith {α : Type} (p : FreeM (ArithQuery ℂ) α) :
    (p.liftM fun q => SumQuery.liftInr (F := UnitStep) q).eval honestUnitArith =
      p.eval ArithQuery.honest :=
  eval_liftInr_liftM _ _ p

/-- Unit-weight cost of an `ArithQuery ℂ` program lifted into `SumQuery UnitStep (ArithQuery ℂ)`
under `honestUnitArith`. -/
theorem cost_liftInr_honestUnitArith_one {α : Type} (p : FreeM (ArithQuery ℂ) α) :
    (p.liftM fun q => SumQuery.liftInr (F := UnitStep) q).cost honestUnitArith
      (fun _ => (1 : ℝ)) = (p.countQueries ArithQuery.honest : ℝ) :=
  cost_liftInr_liftM_one _ _ p

/-- Unconditional correctness of `minWitnessConvFFT`. -/
theorem eval_minWitnessConvFFT {n : ℕ} (a b : Fin n → Bool) :
    IsMinConvWitnessVec a b ((minWitnessConvFFT a b).eval honestUnitArith) :=
  eval_minWitnessConvViaBlock honestUnitArith _
    (fun x y => by rw [eval_liftInr_honestUnitArith, eval_boolConvViaFFT]) a b

/-- Unconditional correctness of `maxWitnessConvFFT`. -/
theorem eval_maxWitnessConvFFT {n : ℕ} (a b : Fin n → Bool) :
    IsMaxConvWitnessVec a b ((maxWitnessConvFFT a b).eval honestUnitArith) :=
  eval_maxWitnessConvViaBlock honestUnitArith _
    (fun x y => by rw [eval_liftInr_honestUnitArith, eval_boolConvViaFFT]) a b

/-- Unconditional $\tilde{O}(n^{3/2})$ total-operation bound for `minWitnessConvFFT`
(Fact 3): at most `64 * n^(3/2) * (log₂ n + 2)` total unit steps
and complex arithmetic operations. -/
theorem cost_minWitnessConvFFT_le {n : ℕ} (hn : 0 < n) (a b : Fin n → Bool) :
    (minWitnessConvFFT a b).cost honestUnitArith (fun _ => (1 : ℝ)) ≤
      64 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
  rw [minWitnessConvFFT]
  have h := cost_minWitnessConvViaBlock_le hn honestUnitArith (fun _ => (1 : ℝ))
    (SumQuery.liftInl .tick) (ct := 1) (τ := 28 * (n : ℝ) * (Nat.log 2 n + 2 : ℝ))
    zero_le_one (by positivity)
    (by simp [FreeM.cost_lift])
    (fun x y => by
      rw [cost_liftInr_honestUnitArith_one]
      exact_mod_cast countQueries_boolConvViaFFT_le ArithQuery.honest hn x y) a b
  have hsqrt_mul : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  have h1 : 2 * Real.sqrt (n : ℝ) * (28 * (n : ℝ) * (Nat.log 2 n + 2 : ℝ)) =
      56 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    rw [← hsqrt_mul]; ring
  have h2 : (8 : ℝ) * 1 * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      8 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    have hlog : (1 : ℝ) ≤ (Nat.log 2 n + 2 : ℝ) := by
      have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  linarith

/-- Unconditional $\tilde{O}(n^{3/2})$ total-operation bound for `maxWitnessConvFFT`. -/
theorem cost_maxWitnessConvFFT_le {n : ℕ} (hn : 0 < n) (a b : Fin n → Bool) :
    (maxWitnessConvFFT a b).cost honestUnitArith (fun _ => (1 : ℝ)) ≤
      64 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
  rw [maxWitnessConvFFT]
  have h := cost_maxWitnessConvViaBlock_le hn honestUnitArith (fun _ => (1 : ℝ))
    (SumQuery.liftInl .tick) (ct := 1) (τ := 28 * (n : ℝ) * (Nat.log 2 n + 2 : ℝ))
    zero_le_one (by positivity)
    (by simp [FreeM.cost_lift])
    (fun x y => by
      rw [cost_liftInr_honestUnitArith_one]
      exact_mod_cast countQueries_boolConvViaFFT_le ArithQuery.honest hn x y) a b
  have hsqrt_mul : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  have h1 : 2 * Real.sqrt (n : ℝ) * (28 * (n : ℝ) * (Nat.log 2 n + 2 : ℝ)) =
      56 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    rw [← hsqrt_mul]; ring
  have h2 : (8 : ℝ) * 1 * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      8 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    have hlog : (1 : ℝ) ≤ (Nat.log 2 n + 2 : ℝ) := by
      have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  linarith

end Papers.arxiv_2309_01136
