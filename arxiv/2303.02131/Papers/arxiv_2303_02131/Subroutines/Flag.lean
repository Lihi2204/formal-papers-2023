module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.Subroutines.Parallel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A.5 `FLAG` Subroutine and Shared `2^(m+1)` Tree-Register Infrastructure

Formalizes big-endian prefix indexing (`prefixVal`, `treePath`), controlled-swap index maps
(`csIndexSwap`, `spfIndexMap`, `flagIndexMap`), the shared `2 ^ (m + 1)`-qubit layout
(`spfDWire`, `spfAWire`, `spfCSBlock`, `mkSpfState`), and Appendix A.5 `FLAG` (`flagCircuit`,
`flagCircuitInv`, Algorithm 5, Fig. 12, Eq. 13) over `{H, S, T, CNOT}`.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix

/-! ### Big-Endian Tree Prefix Indexing and Controlled-Swap Index Maps -/

/-- Big-endian `s`-bit prefix integer `p_s(d) = ∑_{u=0}^{s-1} d_u · 2^{s-1-u}` (Eqs. 8, 14). -/
@[expose] def prefixVal (m : ℕ) (d : Fin m → Bool) : (s : ℕ) → s ≤ m → ℕ
  | 0, _ => 0
  | s + 1, hs => 2 * prefixVal m d s (by omega) + if d ⟨s, by omega⟩ then 1 else 0

theorem prefixVal_zero (m : ℕ) (d : Fin m → Bool) (hs : 0 ≤ m) :
    prefixVal m d 0 hs = 0 := rfl

theorem prefixVal_succ (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s + 1 ≤ m) :
    prefixVal m d (s + 1) hs =
      2 * prefixVal m d s (by omega) + if d ⟨s, by omega⟩ then 1 else 0 := rfl

theorem prefixVal_lt (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m) :
    prefixVal m d s hs < 2 ^ s := by
  induction s with
  | zero => simp [prefixVal]
  | succ s ih =>
    simp only [prefixVal]
    have h1 := ih (by omega)
    rw [pow_succ]
    split_ifs <;> omega

/-- `prefixVal` as an element of `Fin (2 ^ s)`. -/
@[expose] def prefixValFin (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m) : Fin (2 ^ s) :=
  ⟨prefixVal m d s hs, prefixVal_lt m d s hs⟩

theorem prefixValFin_val (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m) :
    (prefixValFin m d s hs).val = prefixVal m d s hs := rfl

theorem prefixValFin_eq (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m) :
    prefixValFin m d s hs = ⟨prefixVal m d s hs, prefixVal_lt m d s hs⟩ := rfl

/-- Recursive tree-path bitstring `d = treePath m a` defined by `d_s = a_{s, p_s(d)}`. -/
def treePathAux (m : ℕ) (a : (s : Fin m) → Fin (2 ^ s.val) → Bool) :
    (k : ℕ) → k ≤ m → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := treePathAux m a k (by omega)
    fun i =>
      if h : i.val < k then prev ⟨i.val, h⟩
      else a ⟨k, by omega⟩ (prefixValFin k prev k le_rfl)

/-- Tree-path bitstring `d : Fin m → Bool` determined by tree basis state `a`. -/
def treePath (m : ℕ) (a : (s : Fin m) → Fin (2 ^ s.val) → Bool) : Fin m → Bool :=
  treePathAux m a m le_rfl

theorem prefixVal_congr {m₁ m₂ : ℕ} (d₁ : Fin m₁ → Bool) (d₂ : Fin m₂ → Bool)
    (s : ℕ) (h₁ : s ≤ m₁) (h₂ : s ≤ m₂)
    (heq : ∀ i : ℕ, (hi : i < s) → d₁ ⟨i, by omega⟩ = d₂ ⟨i, by omega⟩) :
    prefixVal m₁ d₁ s h₁ = prefixVal m₂ d₂ s h₂ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [prefixVal]
    rw [ih (by omega) (by omega) (fun i hi => heq i (by omega)), heq s (by omega)]

theorem treePathAux_prefix (m : ℕ) (a : (s : Fin m) → Fin (2 ^ s.val) → Bool)
    (k : ℕ) (hk : k ≤ m) (i : ℕ) (hi : i < k) :
    treePathAux m a k hk ⟨i, hi⟩ = treePath m a ⟨i, by omega⟩ := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ m) (hkr : k ≤ r),
      treePathAux m a k hk ⟨i, hi⟩ = treePathAux m a r hr ⟨i, by omega⟩ from
    h m le_rfl hk
  intro r hr hkr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hEq : k = r + 1
    · subst hEq; rfl
    · have hle : k ≤ r := by omega
      rw [ih (by omega) hle]
      simp only [treePathAux, show i < r by omega, ↓reduceDIte]

theorem treePath_apply (m : ℕ) (a : (s : Fin m) → Fin (2 ^ s.val) → Bool) (s : Fin m) :
    treePath m a s = a s (prefixValFin m (treePath m a) s.val (le_of_lt s.isLt)) := by
  have h1 := treePathAux_prefix m a (s.val + 1) s.isLt s.val (by omega)
  rw [← h1]
  simp only [treePathAux, lt_irrefl, ↓reduceDIte]
  congr 1
  apply Fin.ext
  exact prefixVal_congr _ _ s.val le_rfl (le_of_lt s.isLt) fun i hi =>
    treePathAux_prefix m a s.val (le_of_lt s.isLt) i hi

/-- Controlled-swap index involution on `Fin (2 ^ s)` for layer `j < s` and control bit `b`:
when `b = true`, swaps `k ↔ k + 2^j` for `k < 2^j`, and fixes all indices `≥ 2^{j+1}`. -/
@[expose] def csIndexSwap (s j : ℕ) (hj : j < s) (b : Bool) (p : Fin (2 ^ s)) : Fin (2 ^ s) :=
  if b = true then
    if h1 : p.val < 2 ^ j then
      ⟨p.val + 2 ^ j, by
        have hpow : 2 ^ (j + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hj
        rw [pow_succ] at hpow; omega⟩
    else if h2 : p.val < 2 ^ (j + 1) then
      ⟨p.val - 2 ^ j, by omega⟩
    else p
  else p

theorem csIndexSwap_eq (s j : ℕ) (hj : j < s) (b : Bool) (p : Fin (2 ^ s)) :
    csIndexSwap s j hj b p =
      if b = true then
        if h1 : p.val < 2 ^ j then
          ⟨p.val + 2 ^ j, by
            have hpow : 2 ^ (j + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hj
            rw [pow_succ] at hpow; omega⟩
        else if h2 : p.val < 2 ^ (j + 1) then
          ⟨p.val - 2 ^ j, by omega⟩
        else p
      else p := rfl

theorem csIndexSwap_invol (s j : ℕ) (hj : j < s) (b : Bool) (p : Fin (2 ^ s)) :
    csIndexSwap s j hj b (csIndexSwap s j hj b p) = p := by
  unfold csIndexSwap
  cases b
  · simp
  · simp only [↓reduceIte]
    have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    by_cases h1 : p.val < 2 ^ j
    · rw [dite_eq_left h1]
      have hnot : ¬ (p.val + 2 ^ j < 2 ^ j) := by omega
      have hlt2 : p.val + 2 ^ j < 2 ^ (j + 1) := by omega
      rw [dite_eq_right hnot, dite_eq_left hlt2]
      exact Fin.ext (by dsimp only; omega)
    · by_cases h2 : p.val < 2 ^ (j + 1)
      · rw [dite_eq_right h1, dite_eq_left h2]
        have hlt1 : p.val - 2 ^ j < 2 ^ j := by omega
        rw [dite_eq_left hlt1]
        exact Fin.ext (by dsimp only; omega)
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]

theorem csIndexSwap_inj (s j : ℕ) (hj : j < s) (b : Bool) :
    Function.Injective (csIndexSwap s j hj b) :=
  Function.Involutive.injective (csIndexSwap_invol s j hj b)

/-- Prefix composition of `r` controlled-swap index maps on `A_s` for `SPF`:
`spfIndexMap m d s hs r hr` applies `csIndexSwap` for `q = 0, ..., r - 1` (outer to inner). -/
@[expose] def spfIndexMap (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m) :
    (r : ℕ) → r ≤ s → Fin (2 ^ s) → Fin (2 ^ s)
  | 0, _ => id
  | r + 1, hr =>
    spfIndexMap m d s hs r (by omega) ∘
      csIndexSwap s (s - 1 - r) (by omega) (d ⟨r, by omega⟩)

theorem spfIndexMap_zero (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m) (hr : 0 ≤ s) :
    spfIndexMap m d s hs 0 hr = id := rfl

theorem spfIndexMap_succ (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m)
    (r : ℕ) (hr : r + 1 ≤ s) :
    spfIndexMap m d s hs (r + 1) hr =
      spfIndexMap m d s hs r (by omega) ∘
        csIndexSwap s (s - 1 - r) (by omega) (d ⟨r, by omega⟩) := rfl

/-- Inverse prefix composition of `r` controlled-swap index maps on `F_s` for `FLAG`:
`flagIndexMap m d s hs r hr` applies `csIndexSwap` for `j = 0, ..., r - 1` (outer to inner). -/
def flagIndexMap (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m) :
    (r : ℕ) → r ≤ s → Fin (2 ^ s) → Fin (2 ^ s)
  | 0, _ => id
  | r + 1, hr =>
    flagIndexMap m d s hs r (by omega) ∘
      csIndexSwap s r (by omega) (d ⟨s - 1 - r, by omega⟩)

theorem spfIndexMap_inj (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m)
    (r : ℕ) (hr : r ≤ s) : Function.Injective (spfIndexMap m d s hs r hr) := by
  induction r with
  | zero => exact Function.injective_id
  | succ r ih => exact (ih (by omega)).comp (csIndexSwap_inj ..)

theorem spfIndexMap_zero_apply (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m) :
    spfIndexMap m d s hs s le_rfl ⟨0, Nat.two_pow_pos s⟩ = prefixValFin m d s hs := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ s) (v : ℕ) (hv : v < 2 ^ (s - r)),
      (spfIndexMap m d s hs r hr ⟨v, lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le s r))⟩).val =
      prefixVal m d r (by omega) * 2 ^ (s - r) + v by
    apply Fin.ext
    simpa [prefixValFin] using h s le_rfl 0 (by simp)
  intro r hr
  induction r with
  | zero => intro v hv; simp [spfIndexMap, prefixVal]
  | succ r ih =>
    intro v hv
    simp only [spfIndexMap, Function.comp_apply, csIndexSwap]
    have hsub : s - r = (s - 1 - r) + 1 := by omega
    have hsub' : s - (r + 1) = s - 1 - r := by omega
    have hv_lt : v < 2 ^ (s - 1 - r) := by rwa [← hsub']
    have hv_sum : v + 2 ^ (s - 1 - r) < 2 ^ (s - r) := by rw [hsub, pow_succ]; omega
    have hv_le : v < 2 ^ (s - r) := lt_of_lt_of_le hv_lt
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    cases hbit : d ⟨r, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (by omega) v hv_le
      rw [hrec, prefixVal, hbit]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hsub, pow_succ, hsub']; ring
    · simp only [↓reduceIte, hv_lt, ↓reduceDIte]
      have hrec := ih (by omega) (v + 2 ^ (s - 1 - r)) hv_sum
      rw [hrec, prefixVal, hbit]
      simp only [↓reduceIte, hsub, pow_succ, hsub']; ring

/-- Exact inverse cancellation between `flagIndexMap` and `spfIndexMap`. -/
theorem flagIndexMap_comp_spfIndexMap (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m)
    (p : Fin (2 ^ s)) :
    flagIndexMap m d s hs s le_rfl (spfIndexMap m d s hs s le_rfl p) = p := by
  let L : List (Fin (2 ^ s) → Fin (2 ^ s)) :=
    (List.finRange s).map fun i => csIndexSwap s (s - 1 - i.val) (by omega) (d ⟨i.val, by omega⟩)
  have hspf : ∀ (k : ℕ) (hk : k ≤ s) (x : Fin (2 ^ s)),
      spfIndexMap m d s hs k hk x =
      ((List.finRange k).map fun i =>
        csIndexSwap s (s - 1 - i.val) (by omega) (d ⟨i.val, by omega⟩)).foldr (· ∘ ·) id x := by
    intro k hk; induction k with
    | zero => intro x; rfl
    | succ k ihk =>
      intro x
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, Function.comp_id, spfIndexMap,
        Function.comp_apply, Fin.val_last]
      have hfoldr_shift : ∀ (M : List (Fin (2 ^ s) → Fin (2 ^ s)))
          (g : Fin (2 ^ s) → Fin (2 ^ s)) (y : Fin (2 ^ s)),
          M.foldr (· ∘ ·) g y = M.foldr (· ∘ ·) id (g y) := by
        intro M; induction M with
        | nil => intro g y; rfl
        | cons f M ihM => intro g y; simp only [List.foldr_cons, Function.comp_apply]; rw [ihM]
      rw [hfoldr_shift, ihk (by omega), List.map_map]
      rfl
  have hflag : ∀ (k : ℕ) (hk : k ≤ s) (x : Fin (2 ^ s)),
      flagIndexMap m d s hs k hk x =
      ((List.finRange k).map fun i =>
        csIndexSwap s i.val (by omega) (d ⟨s - 1 - i.val, by omega⟩)).foldr (· ∘ ·) id x := by
    intro k hk; induction k with
    | zero => intro x; rfl
    | succ k ihk =>
      intro x
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, Function.comp_id, flagIndexMap,
        Function.comp_apply, Fin.val_last]
      have hfoldr_shift : ∀ (M : List (Fin (2 ^ s) → Fin (2 ^ s)))
          (g : Fin (2 ^ s) → Fin (2 ^ s)) (y : Fin (2 ^ s)),
          M.foldr (· ∘ ·) g y = M.foldr (· ∘ ·) id (g y) := by
        intro M; induction M with
        | nil => intro g y; rfl
        | cons f M ihM => intro g y; simp only [List.foldr_cons, Function.comp_apply]; rw [ihM]
      rw [hfoldr_shift, ihk (by omega), List.map_map]
      rfl
  have hrev_eq : ((List.finRange s).map fun i =>
      csIndexSwap s i.val (by omega) (d ⟨s - 1 - i.val, by omega⟩)) = L.reverse := by
    apply List.ext_getElem
    · simp [L]
    · intro idx h1 h2
      simp only [List.length_map, List.length_finRange] at h1
      simp only [L, List.getElem_reverse, List.length_map, List.length_finRange,
        List.getElem_map, List.getElem_finRange]
      have hsub1 : s - 1 - (s - 1 - idx) = idx := by omega
      funext x
      simp [csIndexSwap, hsub1]
  have hrev_cancel : ∀ (M : List (Fin (2 ^ s) → Fin (2 ^ s))),
      (∀ f ∈ M, Function.Involutive f) →
      ∀ x, M.reverse.foldr (· ∘ ·) id (M.foldr (· ∘ ·) id x) = x := by
    intro M hM
    induction M with
    | nil => intro x; rfl
    | cons f M ihM =>
      intro x
      rw [List.reverse_cons, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, Function.comp_id, Function.comp_apply]
      have hfoldr_shift : ∀ (N : List (Fin (2 ^ s) → Fin (2 ^ s)))
          (g : Fin (2 ^ s) → Fin (2 ^ s)) (y : Fin (2 ^ s)),
          N.foldr (· ∘ ·) g y = N.foldr (· ∘ ·) id (g y) := by
        intro N; induction N with
        | nil => intro g y; rfl
        | cons h N ihN => intro g y; simp only [List.foldr_cons, Function.comp_apply]; rw [ihN]
      rw [hfoldr_shift, hM f (List.mem_cons_self ..),
        ihM (fun g hg => hM g (List.mem_cons_of_mem _ hg))]
  rw [hspf s le_rfl, hflag s le_rfl, hrev_eq]
  refine hrev_cancel L (fun f hf => ?_) p
  rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
  exact csIndexSwap_invol s (s - 1 - i.val) (by omega) (d ⟨i.val, by omega⟩)

theorem flagIndexMap_eq_zero_iff (m : ℕ) (d : Fin m → Bool) (s : ℕ) (hs : s ≤ m)
    (p : Fin (2 ^ s)) :
    flagIndexMap m d s hs s le_rfl p = ⟨0, Nat.two_pow_pos s⟩ ↔ p = prefixValFin m d s hs := by
  have hinv_inj : Function.Injective (flagIndexMap m d s hs s le_rfl) := by
    have haux : ∀ (r : ℕ) (hr : r ≤ s), Function.Injective (flagIndexMap m d s hs r hr) := by
      intro r hr; induction r with
      | zero => exact Function.injective_id
      | succ r ih => exact (ih (by omega)).comp (csIndexSwap_inj ..)
    exact haux s le_rfl
  have h0 : flagIndexMap m d s hs s le_rfl (prefixValFin m d s hs) = ⟨0, Nat.two_pow_pos s⟩ := by
    rw [← spfIndexMap_zero_apply m d s hs, flagIndexMap_comp_spfIndexMap]
  constructor
  · intro h; exact hinv_inj (h.trans h0.symm)
  · rintro rfl; exact h0

/-! ### Shared Register Layout on `2 ^ (m + 1)` Qubits for `FLAG` and `SPF` -/

/-- Number of copy-exponent levels for data wire `D_q` (`q < m`): `2 ^ spfCopyExp m q` copies. -/
@[expose] def spfCopyExp (m : ℕ) (q : Fin m) : ℕ := m - 2 - q.val

theorem spfCopyExp_eq (m : ℕ) (q : Fin m) : spfCopyExp m q = m - 2 - q.val := rfl

/-- Data/copy wire `D_{q, k}` (`q < m`, `k < 2 ^ spfCopyExp m q`) in `Fin (2 ^ (m + 1))`. -/
@[expose] def spfDWire (m : ℕ) (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)) : Fin (2 ^ (m + 1)) :=
  ⟨(if q.val + 1 = m then 0 else 2 ^ (m - 2 - q.val)) + k.val, by
    have hk : k.val < 2 ^ (m - 2 - q.val) := k.isLt
    have hpowm : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    by_cases hlast : q.val + 1 = m
    · rw [ite_eq_left hlast]
      have h0 : m - 2 - q.val = 0 := by omega
      have hk1 : k.val < 1 := by simpa [h0] using hk
      have : 0 < 2 ^ m := Nat.two_pow_pos m
      omega
    · rw [ite_eq_right hlast]
      have hle : 2 ^ (m - 1 - q.val) ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsucc : m - 1 - q.val = (m - 2 - q.val) + 1 := by omega
      rw [hsucc, pow_succ] at hle
      omega⟩

/-- Tree/flag wire `A_{s, p}` (`s < m`, `p < 2^s`) in `Fin (2 ^ (m + 1))`. -/
@[expose] def spfAWire (m : ℕ) (s : Fin m) (p : Fin (2 ^ s.val)) : Fin (2 ^ (m + 1)) :=
  ⟨2 ^ m + (2 ^ s.val - 1) + p.val, by
    have hp := p.isLt
    have hle : 2 ^ (s.val + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) s.isLt
    rw [pow_succ] at hle
    have hpos : 1 ≤ 2 ^ s.val := Nat.one_le_two_pow
    rw [pow_succ]
    omega⟩

theorem spfAWire_val (m : ℕ) (s : Fin m) (p : Fin (2 ^ s.val)) :
    (spfAWire m s p).val = 2 ^ m + (2 ^ s.val - 1) + p.val := rfl

theorem spfDWire_lt_two_pow (m : ℕ) (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)) :
    (spfDWire m q k).val < 2 ^ m := by
  dsimp only [spfDWire]
  have hk : k.val < 2 ^ (m - 2 - q.val) := k.isLt
  by_cases hlast : q.val + 1 = m
  · rw [ite_eq_left hlast]
    have h0 : m - 2 - q.val = 0 := by omega
    have hk1 : k.val < 1 := by simpa [h0] using hk
    have : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  · rw [ite_eq_right hlast]
    have hle : 2 ^ (m - 1 - q.val) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsucc : m - 1 - q.val = (m - 2 - q.val) + 1 := by omega
    rw [hsucc, pow_succ] at hle
    omega

theorem spfDWire_ne_spfAWire (m : ℕ) (q : Fin m) (k : Fin (2 ^ spfCopyExp m q))
    (s : Fin m) (p : Fin (2 ^ s.val)) :
    spfDWire m q k ≠ spfAWire m s p := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := spfDWire_lt_two_pow m q k
  dsimp only [spfAWire] at hv
  omega

theorem spfDWire_inj (m : ℕ) {q₁ q₂ : Fin m}
    {k₁ : Fin (2 ^ spfCopyExp m q₁)} {k₂ : Fin (2 ^ spfCopyExp m q₂)}
    (h : spfDWire m q₁ k₁ = spfDWire m q₂ k₂) :
    q₁ = q₂ ∧ k₁.val = k₂.val := by
  have hv := congrArg Fin.val h
  dsimp only [spfDWire] at hv
  have hk1 : k₁.val < 2 ^ (m - 2 - q₁.val) := k₁.isLt
  have hk2 : k₂.val < 2 ^ (m - 2 - q₂.val) := k₂.isLt
  by_cases h1 : q₁.val + 1 = m <;> by_cases h2 : q₂.val + 1 = m
  · rw [ite_eq_left h1, ite_eq_left h2] at hv
    exact ⟨Fin.ext (by omega), by omega⟩
  · rw [ite_eq_left h1, ite_eq_right h2] at hv
    have h0 : m - 2 - q₁.val = 0 := by omega
    have hk1' : k₁.val < 1 := by simpa [h0] using hk1
    have : 1 ≤ 2 ^ (m - 2 - q₂.val) := Nat.one_le_two_pow
    omega
  · rw [ite_eq_right h1, ite_eq_left h2] at hv
    have h0 : m - 2 - q₂.val = 0 := by omega
    have hk2' : k₂.val < 1 := by simpa [h0] using hk2
    have : 1 ≤ 2 ^ (m - 2 - q₁.val) := Nat.one_le_two_pow
    omega
  · rw [ite_eq_right h1, ite_eq_right h2] at hv
    have hq : q₁.val = q₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ ((m - 2 - q₂.val) + 1) ≤ 2 ^ (m - 2 - q₁.val) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hle; omega
      · have hle : 2 ^ ((m - 2 - q₁.val) + 1) ≤ 2 ^ (m - 2 - q₂.val) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hle; omega
    have hv' : 2 ^ (m - 2 - q₁.val) + k₁.val = 2 ^ (m - 2 - q₁.val) + k₂.val := by
      simpa [hq] using hv
    exact ⟨Fin.ext hq, by omega⟩

theorem spfAWire_inj (m : ℕ) {s₁ s₂ : Fin m}
    {p₁ : Fin (2 ^ s₁.val)} {p₂ : Fin (2 ^ s₂.val)}
    (h : spfAWire m s₁ p₁ = spfAWire m s₂ p₂) :
    s₁ = s₂ ∧ p₁.val = p₂.val := by
  have hv := congrArg Fin.val h
  dsimp only [spfAWire] at hv
  have hp1 := p₁.isLt; have hp2 := p₂.isLt
  have hs : s₁.val = s₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 2 ^ (s₁.val + 1) ≤ 2 ^ s₂.val := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at hle
      have : 1 ≤ 2 ^ s₁.val := Nat.one_le_two_pow
      omega
    · have hle : 2 ^ (s₂.val + 1) ≤ 2 ^ s₁.val := Nat.pow_le_pow_right (by norm_num) hgt
      rw [pow_succ] at hle
      have : 1 ≤ 2 ^ s₂.val := Nat.one_le_two_pow
      omega
  have hv' : 2 ^ m + (2 ^ s₁.val - 1) + p₁.val = 2 ^ m + (2 ^ s₁.val - 1) + p₂.val := by
    simpa [hs] using hv
  exact ⟨Fin.ext hs, by omega⟩

/-- Embedding of `D_q` copy wires into `Fin (2 ^ (m + 1))`. -/
@[expose] def spfDEmb (m : ℕ) (q : Fin m) : Fin (2 ^ spfCopyExp m q) ↪ Fin (2 ^ (m + 1)) :=
  ⟨spfDWire m q, fun _ _ h => Fin.ext (spfDWire_inj m h).2⟩

/-- Wire set `S_D(q)` of all copy wires of `D_q`. -/
@[expose] def spfDSet (m : ℕ) (q : Fin m) : Finset (Fin (2 ^ (m + 1))) :=
  Finset.univ.image (spfDWire m q)

theorem spfDSet_eq (m : ℕ) (q : Fin m) :
    spfDSet m q = Finset.univ.image (spfDWire m q) := rfl

/-- Wire set `S_A(s)` of all `2^s` wires of level `A_s`. -/
@[expose] def spfASet (m : ℕ) (s : Fin m) : Finset (Fin (2 ^ (m + 1))) :=
  Finset.univ.image (spfAWire m s)

theorem spfASet_eq (m : ℕ) (s : Fin m) :
    spfASet m s = Finset.univ.image (spfAWire m s) := rfl

theorem spfDSet_disjoint (m : ℕ) {q₁ q₂ : Fin m} (hne : q₁ ≠ q₂) :
    Disjoint (spfDSet m q₁) (spfDSet m q₂) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_image.mp h1 with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨k₂, _, hEq⟩
  exact hne (spfDWire_inj m hEq).1.symm

theorem spfASet_disjoint (m : ℕ) {s₁ s₂ : Fin m} (hne : s₁ ≠ s₂) :
    Disjoint (spfASet m s₁) (spfASet m s₂) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_image.mp h1 with ⟨p₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨p₂, _, hEq⟩
  exact hne (spfAWire_inj m hEq).1.symm

theorem spfDSet_disjoint_spfASet (m : ℕ) (q s : Fin m) :
    Disjoint (spfDSet m q) (spfASet m s) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨p, _, hEq⟩
  exact spfDWire_ne_spfAWire m q k s p hEq.symm

/-! ### Elementary `CS_j(D_q, A_s)` Block on `Fin (2 ^ (m + 1))` -/

/-- Single `CS_j(D_q, A_s)` block (`j < s` and `j ≤ spfCopyExp m q`): applies `2^j` parallel
Fredkin gates swapping `A_{s, k} ↔ A_{s, k + 2^j}` controlled by `D_{q, k}` (`k < 2^j`), in
depth `fredkinDepth = 27` over `{H, S, T, CNOT}`. -/
noncomputable def spfCSBlock (m : ℕ) (q s : Fin m) (j : ℕ)
    (hj_s : j < s.val) (hj_q : j ≤ spfCopyExp m q) : SpacetimeCircuit (2 ^ (m + 1)) :=
  parallelFredkin
    (ctrl := fun k : Fin (2 ^ j) =>
      spfDWire m q ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by norm_num) hj_q)⟩)
    (left := fun k : Fin (2 ^ j) =>
      spfAWire m s ⟨k.val, lt_of_lt_of_le k.isLt
        (Nat.pow_le_pow_right (by norm_num) (le_of_lt hj_s))⟩)
    (right := fun k : Fin (2 ^ j) =>
      spfAWire m s ⟨k.val + 2 ^ j, by
        have hle : 2 ^ (j + 1) ≤ 2 ^ s.val := Nat.pow_le_pow_right (by norm_num) hj_s
        rw [pow_succ] at hle; have := k.isLt; omega⟩)
    (hcl := fun _ => spfDWire_ne_spfAWire m q _ s _)
    (hcr := fun _ => spfDWire_ne_spfAWire m q _ s _)
    (hlr := fun k h => by
      have hv := (spfAWire_inj m h).2
      dsimp only at hv
      have : 0 < 2 ^ j := Nat.two_pow_pos j
      omega)
    (hdisj := fun k₁ k₂ hne => by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have h1_lt := k₁.isLt; have h2_lt := k₂.isLt
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
      · exact hne (Fin.ext (spfDWire_inj m h).2)
      · exact spfDWire_ne_spfAWire m q _ s _ h
      · exact spfDWire_ne_spfAWire m q _ s _ h
      · exact spfDWire_ne_spfAWire m q _ s _ h.symm
      · exact hne (Fin.ext (spfAWire_inj m h).2)
      · have hv := (spfAWire_inj m h).2; dsimp only at hv; omega
      · exact spfDWire_ne_spfAWire m q _ s _ h.symm
      · have hv := (spfAWire_inj m h).2; dsimp only at hv; omega
      · have hv := (spfAWire_inj m h).2; dsimp only at hv; exact hne (Fin.ext (by omega)))

theorem depth_spfCSBlock (m : ℕ) (q s : Fin m) (j : ℕ) (hj_s : j < s.val)
    (hj_q : j ≤ spfCopyExp m q) :
    (spfCSBlock m q s j hj_s hj_q).depth = fredkinDepth :=
  depth_parallelFredkin _ _ _ _ _ _ _

theorem isOver_spfCSBlock_HSTCNOT (m : ℕ) (q s : Fin m) (j : ℕ) (hj_s : j < s.val)
    (hj_q : j ≤ spfCopyExp m q) :
    (spfCSBlock m q s j hj_s hj_q).IsOver gateSetHSTCNOT :=
  isOver_parallelFredkin_HSTCNOT _ _ _ _ _ _ _

theorem spfCSBlock_selfInv (m : ℕ) (q s : Fin m) (j : ℕ) (hj_s : j < s.val)
    (hj_q : j ≤ spfCopyExp m q) (ψ : Qubits (2 ^ (m + 1))) :
    (spfCSBlock m q s j hj_s hj_q).eval ((spfCSBlock m q s j hj_s hj_q).eval ψ) = ψ :=
  parallelFredkin_selfInv _ _ _ _ _ _ _ ψ

theorem wires_spfCSBlock (m : ℕ) (q s : Fin m) (j : ℕ) (hj_s : j < s.val)
    (hj_q : j ≤ spfCopyExp m q) :
    ∀ g ∈ (spfCSBlock m q s j hj_s hj_q).toCircuit,
      ∀ a : Fin g.arity, g.wires a ∈ spfDSet m q ∪ spfASet m s := by
  intro g hg a
  rcases wires_parallelFredkin _ _ _ _ _ _ _ g hg a with ⟨k, hk⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h <;> rw [h]
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)

/-- Classical action of `spfCSBlock`: when all `2^j` control copies `D_{q, k}` equal `b`,
applies `csIndexSwap s.val j hj_s b` to `A_s` and leaves all other wires untouched! -/
theorem eval_spfCSBlock_ket (m : ℕ) (q s : Fin m) (j : ℕ) (hj_s : j < s.val)
    (hj_q : j ≤ spfCopyExp m q) (b : Bool) (x : Fin (2 ^ (m + 1)) → Bool)
    (hctrl : ∀ k : Fin (2 ^ j),
      x (spfDWire m q ⟨k.val, lt_of_lt_of_le k.isLt
        (Nat.pow_le_pow_right (by norm_num) hj_q)⟩) = b) :
    (spfCSBlock m q s j hj_s hj_q).eval (ket x) =
      ket (fun w =>
        if hw : ∃ p : Fin (2 ^ s.val), w = spfAWire m s p then
          x (spfAWire m s (csIndexSwap s.val j hj_s b hw.choose))
        else x w) := by
  rw [spfCSBlock, eval_parallelFredkin_ket]
  congr 1; funext w
  rw [parallelFredkinPerm_apply]
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
  have hkC : ∀ k : Fin (2 ^ j), k.val < 2 ^ spfCopyExp m q := fun k =>
    lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by norm_num) hj_q)
  have hkL : ∀ k : Fin (2 ^ j), k.val < 2 ^ s.val := fun k =>
    lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by norm_num) (le_of_lt hj_s))
  have hkR : ∀ k : Fin (2 ^ j), k.val + 2 ^ j < 2 ^ s.val := fun k => by
    have hle : 2 ^ (j + 1) ≤ 2 ^ s.val := Nat.pow_le_pow_right (by norm_num) hj_s
    have := k.isLt; omega
  by_cases hw : ∃ p : Fin (2 ^ s.val), w = spfAWire m s p
  · rw [dite_eq_left hw]
    set p := hw.choose
    have hwp : w = spfAWire m s p := hw.choose_spec
    cases hb : b
    · have hnot : ¬∃ k : Fin (2 ^ j),
          x (spfDWire m q ⟨k.val, hkC k⟩) = true ∧
          (w = spfAWire m s ⟨k.val, hkL k⟩ ∨ w = spfAWire m s ⟨k.val + 2 ^ j, hkR k⟩) := by
        rintro ⟨k, hk, _⟩; rw [hctrl k, hb] at hk; cases hk
      rw [dite_eq_right hnot, csIndexSwap]
      simp [hwp]
    · by_cases h1 : p.val < 2 ^ j
      · have hex : ∃ k : Fin (2 ^ j),
            x (spfDWire m q ⟨k.val, hkC k⟩) = true ∧
            (w = spfAWire m s ⟨k.val, hkL k⟩ ∨ w = spfAWire m s ⟨k.val + 2 ^ j, hkR k⟩) :=
          ⟨⟨p.val, h1⟩, by rw [hctrl, hb], Or.inl (by rw [hwp])⟩
        rw [dite_eq_left hex]
        have hch : hex.choose.val = p.val := by
          rcases hex.choose_spec.2 with hL | hR
          · have hv := (spfAWire_inj m (hwp.symm.trans hL)).2; dsimp only at hv; omega
          · have hv := (spfAWire_inj m (hwp.symm.trans hR)).2; dsimp only at hv; omega
        have hwL : w = spfAWire m s ⟨hex.choose.val, hkL hex.choose⟩ :=
          hwp.trans (congrArg (spfAWire m s) (Fin.ext hch.symm))
        rw [ite_eq_left hwL]
        simp only [csIndexSwap, ↓reduceIte, h1, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · by_cases h2 : p.val < 2 ^ (j + 1)
        · have hex : ∃ k : Fin (2 ^ j),
              x (spfDWire m q ⟨k.val, hkC k⟩) = true ∧
              (w = spfAWire m s ⟨k.val, hkL k⟩ ∨ w = spfAWire m s ⟨k.val + 2 ^ j, hkR k⟩) :=
            ⟨⟨p.val - 2 ^ j, by omega⟩, by rw [hctrl, hb],
              Or.inr (hwp.trans (congrArg (spfAWire m s) (Fin.ext (by dsimp only; omega))))⟩
          rw [dite_eq_left hex]
          have hch : hex.choose.val = p.val - 2 ^ j := by
            rcases hex.choose_spec.2 with hL | hR
            · have hv := (spfAWire_inj m (hwp.symm.trans hL)).2
              have := hex.choose.isLt; dsimp only at hv; omega
            · have hv := (spfAWire_inj m (hwp.symm.trans hR)).2; dsimp only at hv; omega
          have hwNL : w ≠ spfAWire m s ⟨hex.choose.val, hkL hex.choose⟩ := by
            intro hL
            have hv := (spfAWire_inj m (hwp.symm.trans hL)).2
            have := hex.choose.isLt; dsimp only at hv; omega
          rw [ite_eq_right hwNL]
          simp only [csIndexSwap, ↓reduceIte, h1, h2, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
        · have hnot : ¬∃ k : Fin (2 ^ j),
              x (spfDWire m q ⟨k.val, hkC k⟩) = true ∧
              (w = spfAWire m s ⟨k.val, hkL k⟩ ∨ w = spfAWire m s ⟨k.val + 2 ^ j, hkR k⟩) := by
            rintro ⟨k, _, hL | hR⟩
            · have hv := (spfAWire_inj m (hwp.symm.trans hL)).2
              have := k.isLt; dsimp only at hv; omega
            · have hv := (spfAWire_inj m (hwp.symm.trans hR)).2
              have := k.isLt; dsimp only at hv; omega
          rw [dite_eq_right hnot]
          simp only [csIndexSwap, ↓reduceIte, h1, h2, ↓reduceDIte, hwp]
  · rw [dite_eq_right hw]
    have hnot : ¬∃ k : Fin (2 ^ j),
        x (spfDWire m q ⟨k.val, hkC k⟩) = true ∧
        (w = spfAWire m s ⟨k.val, hkL k⟩ ∨ w = spfAWire m s ⟨k.val + 2 ^ j, hkR k⟩) := by
      rintro ⟨k, _, hL | hR⟩
      · exact hw ⟨_, hL⟩
      · exact hw ⟨_, hR⟩
    rw [dite_eq_right hnot]

/-! ### Shared Basis-State Builder `mkSpfState` -/

/-- Standard basis state builder for the shared `2^(m+1)`-qubit `FLAG`/`SPF` register. -/
@[expose] noncomputable def mkSpfState (m : ℕ)
    (D : (q : Fin m) → Fin (2 ^ spfCopyExp m q) → Bool)
    (A : (s : Fin m) → Fin (2 ^ s.val) → Bool) : Fin (2 ^ (m + 1)) → Bool :=
  fun w =>
    if hD : ∃ (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)), w = spfDWire m q k then
      D hD.choose hD.choose_spec.choose
    else if hA : ∃ (s : Fin m) (p : Fin (2 ^ s.val)), w = spfAWire m s p then
      A hA.choose hA.choose_spec.choose
    else false

theorem mkSpfState_apply (m : ℕ)
    (D : (q : Fin m) → Fin (2 ^ spfCopyExp m q) → Bool)
    (A : (s : Fin m) → Fin (2 ^ s.val) → Bool) (w : Fin (2 ^ (m + 1))) :
    mkSpfState m D A w =
      if hD : ∃ (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)), w = spfDWire m q k then
        D hD.choose hD.choose_spec.choose
      else if hA : ∃ (s : Fin m) (p : Fin (2 ^ s.val)), w = spfAWire m s p then
        A hA.choose hA.choose_spec.choose
      else false := rfl

theorem mkSpfState_D (m : ℕ) (D : (q : Fin m) → Fin (2 ^ spfCopyExp m q) → Bool)
    (A : (s : Fin m) → Fin (2 ^ s.val) → Bool) (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)) :
    mkSpfState m D A (spfDWire m q k) = D q k := by
  unfold mkSpfState
  have hD : ∃ (q' : Fin m) (k' : Fin (2 ^ spfCopyExp m q')),
      spfDWire m q k = spfDWire m q' k' := ⟨q, k, rfl⟩
  rw [dite_eq_left hD]
  have hinj := spfDWire_inj m hD.choose_spec.choose_spec
  have hpair : (⟨hD.choose, hD.choose_spec.choose⟩ : Σ q' : Fin m, Fin (2 ^ spfCopyExp m q')) =
      ⟨q, k⟩ :=
    Sigma.ext hinj.1.symm (by simp [Fin.heq_ext_iff, hinj.1.symm, hinj.2.symm])
  exact congrArg (fun p : Σ q' : Fin m, Fin (2 ^ spfCopyExp m q') => D p.1 p.2) hpair

theorem mkSpfState_A (m : ℕ) (D : (q : Fin m) → Fin (2 ^ spfCopyExp m q) → Bool)
    (A : (s : Fin m) → Fin (2 ^ s.val) → Bool) (s : Fin m) (p : Fin (2 ^ s.val)) :
    mkSpfState m D A (spfAWire m s p) = A s p := by
  unfold mkSpfState
  have hND : ¬∃ (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)),
      spfAWire m s p = spfDWire m q k := by
    rintro ⟨q, k, h⟩; exact spfDWire_ne_spfAWire m q k s p h.symm
  have hA : ∃ (s' : Fin m) (p' : Fin (2 ^ s'.val)),
      spfAWire m s p = spfAWire m s' p' := ⟨s, p, rfl⟩
  rw [dite_eq_right hND, dite_eq_left hA]
  have hinj := spfAWire_inj m hA.choose_spec.choose_spec
  have hpair : (⟨hA.choose, hA.choose_spec.choose⟩ : Σ s' : Fin m, Fin (2 ^ s'.val)) = ⟨s, p⟩ :=
    Sigma.ext hinj.1.symm (by simp [Fin.heq_ext_iff, hinj.1.symm, hinj.2.symm])
  exact congrArg (fun x : Σ s' : Fin m, Fin (2 ^ s'.val) => A x.1 x.2) hpair

theorem mkSpfState_other (m : ℕ) (D : (q : Fin m) → Fin (2 ^ spfCopyExp m q) → Bool)
    (A : (s : Fin m) → Fin (2 ^ s.val) → Bool) (w : Fin (2 ^ (m + 1)))
    (hND : ∀ q k, w ≠ spfDWire m q k) (hNA : ∀ s p, w ≠ spfAWire m s p) :
    mkSpfState m D A w = false := by
  unfold mkSpfState
  have h1 : ¬∃ q k, w = spfDWire m q k := by rintro ⟨q, k, h⟩; exact hND q k h
  have h2 : ¬∃ s p, w = spfAWire m s p := by rintro ⟨s, p, h⟩; exact hNA s p h
  rw [dite_eq_right h1, dite_eq_right h2]

theorem mkSpfState_ext (m : ℕ) {x : Fin (2 ^ (m + 1)) → Bool}
    {D : (q : Fin m) → Fin (2 ^ spfCopyExp m q) → Bool}
    {A : (s : Fin m) → Fin (2 ^ s.val) → Bool}
    (hD : ∀ q k, x (spfDWire m q k) = D q k)
    (hA : ∀ s p, x (spfAWire m s p) = A s p)
    (hO : ∀ w, (∀ q k, w ≠ spfDWire m q k) → (∀ s p, w ≠ spfAWire m s p) → x w = false) :
    x = mkSpfState m D A := by
  funext w
  by_cases hd : ∃ q k, w = spfDWire m q k
  · rcases hd with ⟨q, k, rfl⟩; rw [hD, mkSpfState_D]
  · by_cases ha : ∃ s p, w = spfAWire m s p
    · rcases ha with ⟨s, p, rfl⟩; rw [hA, mkSpfState_A]
    · rw [hO w (fun q k h => hd ⟨q, k, h⟩) (fun s p h => ha ⟨s, p, h⟩),
        mkSpfState_other m D A w (fun q k h => hd ⟨q, k, h⟩) (fun s p h => ha ⟨s, p, h⟩)]

/-! ### Appendix A.5: `FLAG` and `FLAG⁻¹` Over `{H, S, T, CNOT}` (Algorithm 5, Fig. 12, Eq. 13) -/

/-- Step 1 of `FLAG`: flip `F_{s, 0}` to `|1⟩` in parallel for all `s < m` (depth `4`). -/
noncomputable def flagInitX (m : ℕ) : SpacetimeCircuit (2 ^ (m + 1)) :=
  parallelBlock 4
    (fun s : Fin m => circuitX (spfAWire m s ⟨0, Nat.two_pow_pos _⟩))
    (fun s : Fin m => {spfAWire m s ⟨0, Nat.two_pow_pos _⟩})
    (fun _ g hg => arity_pos_of_mem_gateSetHSTCNOT (circuitX_isOver_HSTCNOT _ g hg))
    (fun _ => circuitX_wires_mem _)
    (fun s₁ s₂ hne => by
      rw [Finset.disjoint_singleton]
      intro h; exact hne (spfAWire_inj m h).1)

/-- Step 2 of `FLAG`: copy every `D_q` (`q < m`) into its `2 ^ spfCopyExp m q` copies in parallel
(depth `m`). -/
noncomputable def flagCopy (m : ℕ) : SpacetimeCircuit (2 ^ (m + 1)) :=
  parallelSpacetime m
    (fun q : Fin m => (copyCircuit (spfCopyExp m q)).mapWires (spfDEmb m q))
    (fun q : Fin m => spfDSet m q)
    (fun q g hg a => by
      rw [SpacetimeCircuit.toCircuit_mapWires] at hg
      rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
      exact Finset.mem_image.mpr ⟨g₀.wires a, Finset.mem_univ _, rfl⟩)
    (fun _ _ hne => spfDSet_disjoint m hne)

/-- Exact `{H, S, T, CNOT}` inverse of `flagCopy m` (depth `m`, no `.adjoint` needed!). -/
noncomputable def flagCopyInv (m : ℕ) : SpacetimeCircuit (2 ^ (m + 1)) :=
  parallelSpacetime m
    (fun q : Fin m => (copyCircuitInv (spfCopyExp m q)).mapWires (spfDEmb m q))
    (fun q : Fin m => spfDSet m q)
    (fun q g hg a => by
      rw [SpacetimeCircuit.toCircuit_mapWires] at hg
      rcases List.mem_map.mp hg with ⟨g₀, _, rfl⟩
      exact Finset.mem_image.mpr ⟨g₀.wires a, Finset.mem_univ _, rfl⟩)
    (fun _ _ hne => spfDSet_disjoint m hne)

/-- One stage `j < m - 1` of `FLAG`: runs `CS_j(D_q, F_{q + 1 + j})` in parallel for all
`q < m - 1 - j` in constant depth `fredkinDepth = 27`. -/
noncomputable def flagCSStage (m : ℕ) (j : ℕ) (hj : j + 1 < m) : SpacetimeCircuit (2 ^ (m + 1)) :=
  parallelSpacetime fredkinDepth
    (fun q : Fin (m - 1 - j) =>
      spfCSBlock m ⟨q.val, by omega⟩ ⟨q.val + 1 + j, by omega⟩ j (by dsimp only; omega)
        (by unfold spfCopyExp; dsimp only; omega))
    (fun q : Fin (m - 1 - j) =>
      spfDSet m ⟨q.val, by omega⟩ ∪ spfASet m ⟨q.val + 1 + j, by omega⟩)
    (fun q => wires_spfCSBlock m ⟨q.val, by omega⟩ ⟨q.val + 1 + j, by omega⟩ j
      (by dsimp only; omega) (by unfold spfCopyExp; dsimp only; omega))
    (fun q₁ q₂ hne => by
      have hne_val : q₁.val ≠ q₂.val := fun h => hne (Fin.ext h)
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact spfDSet_disjoint m
            (fun h => hne_val (by have := congrArg Fin.val h; simpa using this))
        · exact spfDSet_disjoint_spfASet ..
      · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact (spfDSet_disjoint_spfASet ..).symm
        · exact spfASet_disjoint m
            (fun h => hne_val (by have := congrArg Fin.val h; dsimp at this; omega)))

/-- Sequential composition of `flagCSStage m 0, ..., flagCSStage m (k - 1)` (`k ≤ m - 1`). -/
noncomputable def flagCSLoop (m : ℕ) : (k : ℕ) → k ≤ m - 1 → SpacetimeCircuit (2 ^ (m + 1))
  | 0, _ => SpacetimeCircuit.empty (2 ^ (m + 1))
  | k + 1, hk => (flagCSLoop m k (by omega)).append (flagCSStage m k (by omega))

/-- Exact `{H, S, T, CNOT}` inverse of `flagCSLoop m k hk`
(reverse order of self-inverse stages). -/
noncomputable def flagCSLoopInv (m : ℕ) : (k : ℕ) → k ≤ m - 1 → SpacetimeCircuit (2 ^ (m + 1))
  | 0, _ => SpacetimeCircuit.empty (2 ^ (m + 1))
  | k + 1, hk => (flagCSStage m k (by omega)).append (flagCSLoopInv m k (by omega))

/-- **`FLAG` (Appendix A.5, Algorithm 5, Fig. 12, Eq. 13)**:
Prepares the one-hot prefix flags `|f_{(s,p)|d}⟩` from `|d⟩_D |0^c⟩ |0^{2^m-1}⟩_F` over
`{H, S, T, CNOT}` in depth `≤ 29 * m + 4` and spacetime allocation `O(m * 2^m)`. -/
noncomputable def flagCircuit (m : ℕ) : SpacetimeCircuit (2 ^ (m + 1)) :=
  (((flagInitX m).append (flagCopy m)).append (flagCSLoop m (m - 1) le_rfl)).append
    (flagCopyInv m)

/-- Exact `{H, S, T, CNOT}` inverse `FLAG⁻¹` (depth `≤ 29 * m + 4`, SA `O(m * 2^m)`). -/
noncomputable def flagCircuitInv (m : ℕ) : SpacetimeCircuit (2 ^ (m + 1)) :=
  (((flagCopy m).append (flagCSLoopInv m (m - 1) le_rfl)).append (flagCopyInv m)).append
    (flagInitX m)

theorem depth_flagCSLoop (m : ℕ) (k : ℕ) (hk : k ≤ m - 1) :
    (flagCSLoop m k hk).depth = fredkinDepth * k := by
  induction k with
  | zero => simp [flagCSLoop, SpacetimeCircuit.depth_empty]
  | succ k ih =>
    simp only [flagCSLoop, SpacetimeCircuit.depth_append, ih (by omega), flagCSStage,
      depth_parallelSpacetime]
    ring

theorem depth_flagCSLoopInv (m : ℕ) (k : ℕ) (hk : k ≤ m - 1) :
    (flagCSLoopInv m k hk).depth = fredkinDepth * k := by
  induction k with
  | zero => simp [flagCSLoopInv, SpacetimeCircuit.depth_empty]
  | succ k ih =>
    simp only [flagCSLoopInv, SpacetimeCircuit.depth_append, ih (by omega), flagCSStage,
      depth_parallelSpacetime]
    ring

theorem depth_flagCircuit_le (m : ℕ) : (flagCircuit m).depth ≤ 29 * m + 4 := by
  simp only [flagCircuit, SpacetimeCircuit.depth_append,
    flagInitX, depth_parallelBlock, flagCopy, flagCopyInv, depth_parallelSpacetime,
    depth_flagCSLoop, fredkinDepth_eq]
  omega

theorem depth_flagCircuitInv_le (m : ℕ) : (flagCircuitInv m).depth ≤ 29 * m + 4 := by
  simp only [flagCircuitInv, SpacetimeCircuit.depth_append,
    flagInitX, depth_parallelBlock, flagCopy, flagCopyInv, depth_parallelSpacetime,
    depth_flagCSLoopInv, fredkinDepth_eq]
  omega

theorem isOver_flagCircuit_HSTCNOT (m : ℕ) : (flagCircuit m).IsOver gateSetHSTCNOT := by
  have h1 : (flagInitX m).IsOver gateSetHSTCNOT :=
    isOver_parallelBlock _ _ _ _ _ _ fun _ => circuitX_isOver_HSTCNOT _
  have h2 : (flagCopy m).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetime _ _ _ _ _ fun q =>
      SpacetimeCircuit.isOver_mapWires _ (isOver_copyCircuit_HSTCNOT _)
  have h2i : (flagCopyInv m).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetime _ _ _ _ _ fun q =>
      SpacetimeCircuit.isOver_mapWires _ (isOver_copyCircuitInv_HSTCNOT _)
  have h3 : ∀ (k : ℕ) (hk : k ≤ m - 1), (flagCSLoop m k hk).IsOver gateSetHSTCNOT := by
    intro k hk; induction k with
    | zero => intro _ h; simp [flagCSLoop, SpacetimeCircuit.toCircuit_empty] at h
    | succ k ih =>
      exact SpacetimeCircuit.isOver_append (ih (by omega))
        (isOver_parallelSpacetime _ _ _ _ _ fun _ => isOver_spfCSBlock_HSTCNOT m _ _ _ _ _)
  exact SpacetimeCircuit.isOver_append
    (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append h1 h2) (h3 _ le_rfl)) h2i

theorem isOver_flagCircuitInv_HSTCNOT (m : ℕ) : (flagCircuitInv m).IsOver gateSetHSTCNOT := by
  have h1 : (flagInitX m).IsOver gateSetHSTCNOT :=
    isOver_parallelBlock _ _ _ _ _ _ fun _ => circuitX_isOver_HSTCNOT _
  have h2 : (flagCopy m).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetime _ _ _ _ _ fun q =>
      SpacetimeCircuit.isOver_mapWires _ (isOver_copyCircuit_HSTCNOT _)
  have h2i : (flagCopyInv m).IsOver gateSetHSTCNOT :=
    isOver_parallelSpacetime _ _ _ _ _ fun q =>
      SpacetimeCircuit.isOver_mapWires _ (isOver_copyCircuitInv_HSTCNOT _)
  have h3 : ∀ (k : ℕ) (hk : k ≤ m - 1), (flagCSLoopInv m k hk).IsOver gateSetHSTCNOT := by
    intro k hk; induction k with
    | zero => intro _ h; simp [flagCSLoopInv, SpacetimeCircuit.toCircuit_empty] at h
    | succ k ih =>
      exact SpacetimeCircuit.isOver_append
        (isOver_parallelSpacetime _ _ _ _ _ fun _ => isOver_spfCSBlock_HSTCNOT m _ _ _ _ _)
        (ih (by omega))
  exact SpacetimeCircuit.isOver_append
    (SpacetimeCircuit.isOver_append (SpacetimeCircuit.isOver_append h2 (h3 _ le_rfl)) h2i) h1

theorem spacetimeAlloc_flagCircuit_le (m : ℕ) :
    (flagCircuit m).spacetimeAlloc ≤ (29 * m + 4) * 2 ^ (m + 1) :=
  (SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits _).trans
    (Nat.mul_le_mul_right _ (depth_flagCircuit_le m))

theorem spacetimeAlloc_flagCircuitInv_le (m : ℕ) :
    (flagCircuitInv m).spacetimeAlloc ≤ (29 * m + 4) * 2 ^ (m + 1) :=
  (SpacetimeCircuit.spacetimeAlloc_le_depth_mul_qubits _).trans
    (Nat.mul_le_mul_right _ (depth_flagCircuitInv_le m))

theorem eval_flagCopyInv_flagCopy (m : ℕ) (ψ : Qubits (2 ^ (m + 1))) :
    (flagCopyInv m).eval ((flagCopy m).eval ψ) = ψ := by
  refine eval_parallelSpacetime_inv m m _ _ _ _ _ _
    (fun q => by rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuit]; dsimp [spfCopyExp]; omega)
    (fun q => by
      rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuitInv]; dsimp [spfCopyExp]; omega)
    (fun q φ => SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) φ) ψ
  have hx : ket x = embedKet (spfDEmb m q) x (ket (x ∘ spfDEmb m q)) := by
    rw [embedKet_ket, embedState_self]
  conv_lhs => rw [hx]
  rw [SpacetimeCircuit.eval_mapWires_embedKet, SpacetimeCircuit.eval_mapWires_embedKet,
    eval_copyCircuitInv_copyCircuit, ← hx]

theorem eval_flagCopy_flagCopyInv (m : ℕ) (ψ : Qubits (2 ^ (m + 1))) :
    (flagCopy m).eval ((flagCopyInv m).eval ψ) = ψ :=
  (flagCopyInv m).eval.injective (eval_flagCopyInv_flagCopy m _)

theorem eval_flagCSStage_selfInv (m : ℕ) (j : ℕ) (hj : j + 1 < m) (ψ : Qubits (2 ^ (m + 1))) :
    (flagCSStage m j hj).eval ((flagCSStage m j hj).eval ψ) = ψ :=
  eval_parallelSpacetime_inv fredkinDepth fredkinDepth _ _ _ _ _ _
    (fun _ => by rw [depth_spfCSBlock]) (fun _ => by rw [depth_spfCSBlock])
    (fun _ φ => spfCSBlock_selfInv ..) ψ

theorem eval_flagCSLoopInv_flagCSLoop (m : ℕ) (k : ℕ) (hk : k ≤ m - 1)
    (ψ : Qubits (2 ^ (m + 1))) :
    (flagCSLoopInv m k hk).eval ((flagCSLoop m k hk).eval ψ) = ψ := by
  induction k generalizing ψ with
  | zero =>
    simp [flagCSLoop, flagCSLoopInv, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty]
  | succ k ih =>
    rw [flagCSLoop, flagCSLoopInv, SpacetimeCircuit.eval_append, SpacetimeCircuit.eval_append,
      eval_flagCSStage_selfInv, ih (by omega)]

theorem eval_flagInitX_selfInv (m : ℕ) (ψ : Qubits (2 ^ (m + 1))) :
    (flagInitX m).eval ((flagInitX m).eval ψ) = ψ := by
  have hmat := matrix_parallelBlock 4
    (fun s : Fin m => circuitX (spfAWire m s ⟨0, Nat.two_pow_pos _⟩))
    (fun s : Fin m => {spfAWire m s ⟨0, Nat.two_pow_pos _⟩})
    (fun _ g hg => arity_pos_of_mem_gateSetHSTCNOT (circuitX_isOver_HSTCNOT _ g hg))
    (fun _ => circuitX_wires_mem _)
    (fun s₁ s₂ hne => by rw [Finset.disjoint_singleton]; intro h; exact hne (spfAWire_inj m h).1)
    (fun _ => le_rfl)
  have hket : ∀ y : Fin (2 ^ (m + 1)) → Bool,
      (flagInitX m).eval (ket y) =
      ket (fun w => if ∃ s ∈ List.finRange m, w = spfAWire m s ⟨0, Nat.two_pow_pos _⟩
        then !y w else y w) := by
    intro y
    change (unitaryEquiv (parallelBlock 4 _ _ _ _ _).matrix) _ = _
    rw [hmat]
    change Circuit.eval ((List.finRange m).flatMap fun s : Fin m =>
      circuitX (spfAWire m s ⟨0, Nat.two_pow_pos _⟩)) _ = _
    have haux : ∀ (ss : List (Fin m)), ss.Nodup → ∀ z : Fin (2 ^ (m + 1)) → Bool,
        Circuit.eval (ss.flatMap fun s : Fin m =>
          circuitX (spfAWire m s ⟨0, Nat.two_pow_pos _⟩)) (ket z) =
        ket (fun w => if ∃ s ∈ ss, w = spfAWire m s ⟨0, Nat.two_pow_pos _⟩ then !z w else z w) := by
      intro ss hnd; induction ss with
      | nil => intro z; simp
      | cons s ss ih =>
        intro z; rcases List.nodup_cons.mp hnd with ⟨hs_not, hnd'⟩
        rw [List.flatMap_cons, Circuit.eval_append, circuitX_implementsPerm, ih hnd']
        congr 1; funext w
        by_cases hws : w = spfAWire m s ⟨0, Nat.two_pow_pos _⟩
        · have hnot : ¬∃ s' ∈ ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩ := by
            rintro ⟨s', hs', hEq⟩
            exact hs_not ((spfAWire_inj m (hws.symm.trans hEq)).1 ▸ hs')
          have hmem : ∃ s' ∈ s :: ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩ :=
            ⟨s, List.mem_cons_self .., hws⟩
          rw [ite_eq_right hnot, ite_eq_left hmem, hws]
          dsimp only; rw [Function.update_self]
        · have hiff : (∃ s' ∈ s :: ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩) ↔
              (∃ s' ∈ ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩) := by
            constructor
            · rintro ⟨s', hs', hEq⟩
              rcases List.mem_cons.mp hs' with rfl | hs''
              · exact absurd hEq hws
              · exact ⟨s', hs'', hEq⟩
            · rintro ⟨s', hs', hEq⟩; exact ⟨s', List.mem_cons_of_mem _ hs', hEq⟩
          dsimp only
          rw [Function.update_of_ne hws]
          by_cases hss : ∃ s' ∈ ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩
          · rw [ite_eq_left hss, ite_eq_left (hiff.mpr hss)]
          · rw [ite_eq_right hss, ite_eq_right (mt hiff.mp hss)]
    exact haux (List.finRange m) (List.nodup_finRange m) y
  refine SpacetimeCircuit.eval_inv_of_ket _ _ (fun x => ?_) ψ
  rw [hket, hket]
  congr 1; funext w
  by_cases h : ∃ s ∈ List.finRange m, w = spfAWire m s ⟨0, Nat.two_pow_pos _⟩
  · rw [ite_eq_left h, ite_eq_left h, Bool.not_not]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Exact inversion identity `FLAG⁻¹ · FLAG = I` on arbitrary quantum states. -/
theorem eval_flagCircuitInv_flagCircuit (m : ℕ) (ψ : Qubits (2 ^ (m + 1))) :
    (flagCircuitInv m).eval ((flagCircuit m).eval ψ) = ψ := by
  simp only [flagCircuit, flagCircuitInv, SpacetimeCircuit.eval_append]
  rw [eval_flagCopy_flagCopyInv, eval_flagCSLoopInv_flagCSLoop, eval_flagCopyInv_flagCopy,
    eval_flagInitX_selfInv]

theorem eval_flagInitX_ket (m : ℕ) (d : Fin m → Bool) :
    (flagInitX m).eval
      (ket (mkSpfState m (fun q k => if k.val = 0 then d q else false) (fun _ _ => false))) =
      ket (mkSpfState m (fun q k => if k.val = 0 then d q else false)
        (fun _ p => decide (p.val = 0))) := by
  have hmat := matrix_parallelBlock 4
    (fun s : Fin m => circuitX (spfAWire m s ⟨0, Nat.two_pow_pos _⟩))
    (fun s : Fin m => {spfAWire m s ⟨0, Nat.two_pow_pos _⟩})
    (fun _ g hg => arity_pos_of_mem_gateSetHSTCNOT (circuitX_isOver_HSTCNOT _ g hg))
    (fun _ => circuitX_wires_mem _)
    (fun s₁ s₂ hne => by rw [Finset.disjoint_singleton]; intro h; exact hne (spfAWire_inj m h).1)
    (fun _ => le_rfl)
  change (unitaryEquiv (parallelBlock 4 _ _ _ _ _).matrix) _ = _
  rw [hmat]
  change Circuit.eval ((List.finRange m).flatMap fun s : Fin m =>
    circuitX (spfAWire m s ⟨0, Nat.two_pow_pos _⟩)) _ = _
  have haux : ∀ (ss : List (Fin m)), ss.Nodup → ∀ y : Fin (2 ^ (m + 1)) → Bool,
      Circuit.eval (ss.flatMap fun s : Fin m =>
        circuitX (spfAWire m s ⟨0, Nat.two_pow_pos _⟩)) (ket y) =
      ket (fun w => if ∃ s ∈ ss, w = spfAWire m s ⟨0, Nat.two_pow_pos _⟩ then !y w else y w) := by
    intro ss hnd; induction ss with
    | nil => intro y; simp
    | cons s ss ih =>
      intro y; rcases List.nodup_cons.mp hnd with ⟨hs_not, hnd'⟩
      rw [List.flatMap_cons, Circuit.eval_append, circuitX_implementsPerm, ih hnd']
      congr 1; funext w
      by_cases hws : w = spfAWire m s ⟨0, Nat.two_pow_pos _⟩
      · have hnot : ¬∃ s' ∈ ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩ := by
          rintro ⟨s', hs', hEq⟩
          exact hs_not ((spfAWire_inj m (hws.symm.trans hEq)).1 ▸ hs')
        have hmem : ∃ s' ∈ s :: ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩ :=
          ⟨s, List.mem_cons_self .., hws⟩
        rw [ite_eq_right hnot, ite_eq_left hmem, hws]
        dsimp only; rw [Function.update_self]
      · have hiff : (∃ s' ∈ s :: ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩) ↔
            (∃ s' ∈ ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩) := by
          constructor
          · rintro ⟨s', hs', hEq⟩
            rcases List.mem_cons.mp hs' with rfl | hs''
            · exact absurd hEq hws
            · exact ⟨s', hs'', hEq⟩
          · rintro ⟨s', hs', hEq⟩; exact ⟨s', List.mem_cons_of_mem _ hs', hEq⟩
        dsimp only
        rw [Function.update_of_ne hws]
        by_cases hss : ∃ s' ∈ ss, w = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩
        · rw [ite_eq_left hss, ite_eq_left (hiff.mpr hss)]
        · rw [ite_eq_right hss, ite_eq_right (mt hiff.mp hss)]
  rw [haux (List.finRange m) (List.nodup_finRange m)]
  congr 1
  apply mkSpfState_ext
  · intro q k
    have hnot : ¬∃ s ∈ List.finRange m, spfDWire m q k = spfAWire m s ⟨0, Nat.two_pow_pos _⟩ := by
      rintro ⟨s, _, h⟩; exact spfDWire_ne_spfAWire m q k s _ h
    rw [ite_eq_right hnot, mkSpfState_D]
  · intro s p
    rw [mkSpfState_A]
    by_cases hp : p.val = 0
    · have hex : ∃ s' ∈ List.finRange m, spfAWire m s p = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩ :=
        ⟨s, List.mem_finRange s, by congr 1; exact Fin.ext hp⟩
      rw [ite_eq_left hex]; simp [hp]
    · have hnot : ¬∃ s' ∈ List.finRange m,
          spfAWire m s p = spfAWire m s' ⟨0, Nat.two_pow_pos _⟩ := by
        rintro ⟨s', _, h⟩; exact hp (spfAWire_inj m h).2
      rw [ite_eq_right hnot]; simp [hp]
  · intro w hND hNA
    have hnot : ¬∃ s ∈ List.finRange m, w = spfAWire m s ⟨0, Nat.two_pow_pos _⟩ := by
      rintro ⟨s, _, h⟩; exact hNA s _ h
    rw [ite_eq_right hnot, mkSpfState_other m _ _ w hND hNA]

/-- Helper: lifting `copyCircuit t` along an embedding `e` copies `e 0` onto all `e k` when
`e 1..e (2^t-1)` are `|0⟩`, leaving all wires outside the range of `e` untouched. -/
theorem eval_copyCircuit_mapWires_ket {Q : ℕ} (t : ℕ) (e : Fin (2 ^ t) ↪ Fin Q)
    (b : Bool) (x : Fin Q → Bool)
    (h0 : x (e ⟨0, Nat.two_pow_pos t⟩) = b)
    (hrest : ∀ k : Fin (2 ^ t), k.val ≠ 0 → x (e k) = false) :
    ((copyCircuit t).mapWires e).eval (ket x) =
      ket (fun w => if ∃ k : Fin (2 ^ t), w = e k then b else x w) := by
  have hx : x ∘ e = fun k => if k.val = 0 then b else false := by
    funext k; by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, Nat.two_pow_pos t⟩ := Fin.ext hk
      rw [ite_eq_left hk]; exact hk0 ▸ h0
    · rw [ite_eq_right hk]; exact hrest k hk
  rw [SpacetimeCircuit.eval_mapWires_ket e (copyCircuit t) x (fun _ => b)
    (by rw [hx]; exact eval_copyCircuit_ket t b)]
  congr 1; funext w
  by_cases h : ∃ k : Fin (2 ^ t), e k = w
  · rcases h with ⟨k, rfl⟩
    rw [embedState_apply_emb, ite_eq_left ⟨k, rfl⟩]
  · rw [embedState_apply_not_mem e x (fun _ => b) w h,
      ite_eq_right (by rintro ⟨k, rfl⟩; exact h ⟨k, rfl⟩)]

theorem eval_flagCopy_ket (m : ℕ) (d : Fin m → Bool)
    (A : (s : Fin m) → Fin (2 ^ s.val) → Bool) :
    (flagCopy m).eval (ket (mkSpfState m (fun q k => if k.val = 0 then d q else false) A)) =
      ket (mkSpfState m (fun q _ => d q) A) := by
  have hmat := matrix_parallelSpacetime m
    (fun q : Fin m => (copyCircuit (spfCopyExp m q)).mapWires (spfDEmb m q))
    (fun q : Fin m => spfDSet m q)
    (fun q g hg a => by
      rw [SpacetimeCircuit.toCircuit_mapWires, Circuit.mapWires] at hg
      rcases List.mem_map.mp hg with ⟨g', _, rfl⟩
      exact Finset.mem_image.mpr ⟨g'.wires a, Finset.mem_univ _, rfl⟩)
    (fun _ _ hne => spfDSet_disjoint m hne)
    (fun q => by
      rw [SpacetimeCircuit.depth_mapWires, depth_copyCircuit]; dsimp [spfCopyExp]; omega)
  change (unitaryEquiv (parallelSpacetime m _ _ _ _).matrix) _ = _
  rw [hmat]
  change Circuit.eval ((List.finRange m).flatMap fun q : Fin m =>
    ((copyCircuit (spfCopyExp m q)).mapWires (spfDEmb m q)).toCircuit) _ = _
  have haux : ∀ (qs : List (Fin m)), qs.Nodup →
      ∀ (D : (q : Fin m) → Fin (2 ^ spfCopyExp m q) → Bool),
      (∀ q ∈ qs, ∀ k : Fin (2 ^ spfCopyExp m q), D q k = if k.val = 0 then d q else false) →
      Circuit.eval (qs.flatMap fun q : Fin m =>
        ((copyCircuit (spfCopyExp m q)).mapWires (spfDEmb m q)).toCircuit)
        (ket (mkSpfState m D A)) =
      ket (mkSpfState m (fun q k => if q ∈ qs then d q else D q k) A) := by
    intro qs hnd; induction qs with
    | nil => intro D _; simp
    | cons q qs ih =>
      intro D hD
      rcases List.nodup_cons.mp hnd with ⟨hq_not, hnd'⟩
      rw [List.flatMap_cons, Circuit.eval_append]
      have h1 : Circuit.eval (((copyCircuit (spfCopyExp m q)).mapWires (spfDEmb m q)).toCircuit)
          (ket (mkSpfState m D A)) =
          ket (mkSpfState m (fun q' k => if q' = q then d q else D q' k) A) := by
        change ((copyCircuit (spfCopyExp m q)).mapWires (spfDEmb m q)).eval _ = _
        rw [eval_copyCircuit_mapWires_ket (spfCopyExp m q) (spfDEmb m q) (d q) (mkSpfState m D A)
          (by change mkSpfState m D A (spfDWire m q ⟨0, _⟩) = d q
              rw [mkSpfState_D, hD q (List.mem_cons_self ..)]; simp)
          (fun k hk => by
            change mkSpfState m D A (spfDWire m q k) = false
            rw [mkSpfState_D, hD q (List.mem_cons_self ..)]; simp [hk])]
        congr 1
        apply mkSpfState_ext
        · intro q' k'
          by_cases hqq : q' = q
          · subst hqq
            rw [ite_eq_left ⟨k', rfl⟩, ite_eq_left rfl]
          · have hnot : ¬∃ k, spfDWire m q' k' = spfDEmb m q k := by
              rintro ⟨k, h⟩; exact hqq (spfDWire_inj m h).1
            rw [ite_eq_right hnot, ite_eq_right hqq, mkSpfState_D]
        · intro s p
          have hnot : ¬∃ k, spfAWire m s p = spfDEmb m q k := by
            rintro ⟨k, h⟩; exact spfDWire_ne_spfAWire m q k s p h.symm
          rw [ite_eq_right hnot, mkSpfState_A]
        · intro w hND hNA
          have hnot : ¬∃ k, w = spfDEmb m q k := by rintro ⟨k, h⟩; exact hND q k h
          rw [ite_eq_right hnot, mkSpfState_other m D A w hND hNA]
      rw [h1, ih hnd' _ (fun q' hq' k => by
        have hne : q' ≠ q := fun h => hq_not (h ▸ hq')
        rw [ite_eq_right hne, hD q' (List.mem_cons_of_mem _ hq') k])]
      congr 2; funext q' k
      by_cases hqq : q' = q
      · subst hqq; simp
      · simp [hqq]
  rw [haux (List.finRange m) (List.nodup_finRange m) _ (fun _ _ _ => rfl)]
  congr 2; funext q k; simp [List.mem_finRange]

theorem eval_flagCSStage_ket (m : ℕ) (j : ℕ) (hj : j + 1 < m) (d : Fin m → Bool)
    (A : (s : Fin m) → Fin (2 ^ s.val) → Bool) :
    (flagCSStage m j hj).eval (ket (mkSpfState m (fun q _ => d q) A)) =
      ket (mkSpfState m (fun q _ => d q) fun s p =>
        if hs : j < s.val then
          A s (csIndexSwap s.val j hs (d ⟨s.val - 1 - j, by omega⟩) p)
        else A s p) := by
  have hmat := matrix_parallelSpacetime fredkinDepth
    (fun q : Fin (m - 1 - j) =>
      spfCSBlock m ⟨q.val, by omega⟩ ⟨q.val + 1 + j, by omega⟩ j (by dsimp only; omega)
        (by unfold spfCopyExp; dsimp only; omega))
    (fun q : Fin (m - 1 - j) =>
      spfDSet m ⟨q.val, by omega⟩ ∪ spfASet m ⟨q.val + 1 + j, by omega⟩)
    (fun q => wires_spfCSBlock m ⟨q.val, by omega⟩ ⟨q.val + 1 + j, by omega⟩ j
      (by dsimp only; omega) (by unfold spfCopyExp; dsimp only; omega))
    (fun q₁ q₂ hne => by
      have hne_val : q₁.val ≠ q₂.val := fun h => hne (Fin.ext h)
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact spfDSet_disjoint m
            (fun h => hne_val (by have := congrArg Fin.val h; simpa using this))
        · exact spfDSet_disjoint_spfASet ..
      · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · exact (spfDSet_disjoint_spfASet ..).symm
        · exact spfASet_disjoint m
            (fun h => hne_val (by have := congrArg Fin.val h; dsimp at this; omega)))
    (fun _ => by rw [depth_spfCSBlock])
  change (unitaryEquiv (parallelSpacetime fredkinDepth _ _ _ _).matrix) _ = _
  rw [hmat]
  change Circuit.eval ((List.finRange (m - 1 - j)).flatMap fun q : Fin (m - 1 - j) =>
    (spfCSBlock m ⟨q.val, by omega⟩ ⟨q.val + 1 + j, by omega⟩ j (by dsimp only; omega)
      (by unfold spfCopyExp; dsimp only; omega)).toCircuit) _ = _
  have haux : ∀ (qs : List (Fin (m - 1 - j))), qs.Nodup →
      ∀ (B : (s : Fin m) → Fin (2 ^ s.val) → Bool),
      Circuit.eval (qs.flatMap fun q : Fin (m - 1 - j) =>
        (spfCSBlock m ⟨q.val, by omega⟩ ⟨q.val + 1 + j, by omega⟩ j (by dsimp only; omega)
          (by unfold spfCopyExp; dsimp only; omega)).toCircuit)
        (ket (mkSpfState m (fun q _ => d q) B)) =
      ket (mkSpfState m (fun q _ => d q) fun s p =>
        if h : ∃ q ∈ qs, s.val = q.val + 1 + j then
          B s (csIndexSwap s.val j (by rcases h with ⟨q, _, hs⟩; omega)
            (d ⟨s.val - 1 - j, by omega⟩) p)
        else B s p) := by
    intro qs hnd; induction qs with
    | nil => intro B; simp
    | cons q qs ih =>
      intro B; rcases List.nodup_cons.mp hnd with ⟨hq_not, hnd'⟩
      rw [List.flatMap_cons, Circuit.eval_append]
      let sq : Fin m := ⟨q.val + 1 + j, by omega⟩
      have h1 : Circuit.eval (spfCSBlock m ⟨q.val, by omega⟩ sq j (by dsimp [sq]; omega)
            (by unfold spfCopyExp; dsimp only; omega)).toCircuit
          (ket (mkSpfState m (fun q _ => d q) B)) =
          ket (mkSpfState m (fun q _ => d q) fun s p =>
            if hs : s = sq then
              B s (csIndexSwap s.val j (by rw [hs]; dsimp [sq]; omega) (d ⟨q.val, by omega⟩) p)
            else B s p) := by
        change (spfCSBlock m ⟨q.val, by omega⟩ sq j _ _).eval _ = _
        rw [eval_spfCSBlock_ket m ⟨q.val, by omega⟩ sq j _ _ (d ⟨q.val, by omega⟩) _
          (fun k => mkSpfState_D ..)]
        congr 1; apply mkSpfState_ext
        · intro q' k'
          have hnot : ¬∃ p, spfDWire m q' k' = spfAWire m sq p := by
            rintro ⟨p, h⟩; exact spfDWire_ne_spfAWire m q' k' sq p h
          rw [dite_eq_right hnot, mkSpfState_D]
        · intro s p
          by_cases hs : s = sq
          · subst hs
            have hex : ∃ p', spfAWire m sq p = spfAWire m sq p' := ⟨p, rfl⟩
            have hch : hex.choose = p := Fin.ext (spfAWire_inj m hex.choose_spec).2.symm
            rw [dite_eq_left hex, dite_eq_left rfl, hch, mkSpfState_A]
          · have hnot : ¬∃ p', spfAWire m s p = spfAWire m sq p' := by
              rintro ⟨p', h⟩; exact hs (spfAWire_inj m h).1
            rw [dite_eq_right hnot, dite_eq_right hs, mkSpfState_A]
        · intro w hND hNA
          have hnot : ¬∃ p', w = spfAWire m sq p' := by rintro ⟨p', h⟩; exact hNA sq p' h
          rw [dite_eq_right hnot, mkSpfState_other m _ _ w hND hNA]
      rw [h1, ih hnd']
      congr 2; funext s p
      by_cases hsq : s = sq
      · subst hsq
        have hnot_qs : ¬∃ q' ∈ qs, sq.val = q'.val + 1 + j := by
          rintro ⟨q', hq', hEq⟩
          exact hq_not ((Fin.ext (by dsimp [sq] at hEq; omega) : q = q') ▸ hq')
        have hmem : ∃ q' ∈ q :: qs, sq.val = q'.val + 1 + j := ⟨q, List.mem_cons_self .., rfl⟩
        rw [dite_eq_right hnot_qs, dite_eq_left rfl, dite_eq_left hmem]
        have hidx : (⟨sq.val - 1 - j, by omega⟩ : Fin m) = ⟨q.val, by omega⟩ :=
          Fin.ext (by dsimp [sq]; omega)
        rw [hidx]
      · have hiff : (∃ q' ∈ q :: qs, s.val = q'.val + 1 + j) ↔
            (∃ q' ∈ qs, s.val = q'.val + 1 + j) := by
          constructor
          · rintro ⟨q', hq', hEq⟩
            rcases List.mem_cons.mp hq' with rfl | hq''
            · exact absurd (Fin.ext hEq) hsq
            · exact ⟨q', hq'', hEq⟩
          · rintro ⟨q', hq', hEq⟩; exact ⟨q', List.mem_cons_of_mem _ hq', hEq⟩
        by_cases hqs : ∃ q' ∈ qs, s.val = q'.val + 1 + j
        · rw [dite_eq_left hqs, dite_eq_right hsq, dite_eq_left (hiff.mpr hqs)]
        · rw [dite_eq_right hqs, dite_eq_right hsq, dite_eq_right (mt hiff.mp hqs)]
  rw [haux (List.finRange (m - 1 - j)) (List.nodup_finRange _) A]
  congr 2; funext s p
  have hiff : (∃ q ∈ List.finRange (m - 1 - j), s.val = q.val + 1 + j) ↔ j < s.val := by
    constructor
    · rintro ⟨q, _, hEq⟩; omega
    · intro hlt
      exact ⟨⟨s.val - 1 - j, by omega⟩, List.mem_finRange _, by dsimp only; omega⟩
  by_cases hs : j < s.val
  · rw [dite_eq_left (hiff.mpr hs), dite_eq_left hs]
  · rw [dite_eq_right (mt hiff.mp hs), dite_eq_right hs]

/-- **Exact Action of `FLAG` (Appendix A.5, Eq. 13)**:
On `|d⟩_D |0^c⟩ |0^{2^m - 1}⟩_F`, `flagCircuit m` leaves `|d⟩_D |0^c⟩` unchanged and sets each
flag wire `F_{s, p}` to `decide (p = prefixVal m d s)`! -/
theorem eval_flagCircuit_ket (m : ℕ) (d : Fin m → Bool) :
    (flagCircuit m).eval
      (ket (mkSpfState m (fun q k => if k.val = 0 then d q else false) (fun _ _ => false))) =
      ket (mkSpfState m (fun q k => if k.val = 0 then d q else false)
        (fun s p => decide (p = prefixValFin m d s.val (le_of_lt s.isLt)))) := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ m - 1),
      (flagCSLoop m k hk).eval
        (ket (mkSpfState m (fun q _ => d q) (fun _ p => decide (p.val = 0)))) =
      ket (mkSpfState m (fun q _ => d q) fun s p =>
        decide ((flagIndexMap m d s.val (le_of_lt s.isLt)
          (min k s.val) (Nat.min_le_right _ _) p).val = 0)) := by
    intro k hk; induction k with
    | zero =>
      simp [flagCSLoop, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_empty, flagIndexMap]
    | succ k ih =>
      rw [flagCSLoop, SpacetimeCircuit.eval_append, ih (by omega), eval_flagCSStage_ket]
      congr 2; funext s p
      by_cases hs : k < s.val
      · rw [dite_eq_left hs]
        have hm1 : min (k + 1) s.val = k + 1 := Nat.min_eq_left hs
        have hm0 : min k s.val = k := Nat.min_eq_left (by omega)
        have hstep : flagIndexMap m d s.val (le_of_lt s.isLt)
            (min (k + 1) s.val) (Nat.min_le_right _ _) p =
            flagIndexMap m d s.val (le_of_lt s.isLt) (min k s.val) (Nat.min_le_right _ _)
              (csIndexSwap s.val k hs (d ⟨s.val - 1 - k, by omega⟩) p) := by
          have h1 : ∀ (a b : ℕ) (ha : a ≤ s.val) (hb : b ≤ s.val) (x : Fin (2 ^ s.val)), a = b →
              flagIndexMap m d s.val (le_of_lt s.isLt) a ha x =
              flagIndexMap m d s.val (le_of_lt s.isLt) b hb x := by
            rintro a _ _ _ _ rfl; rfl
          rw [h1 _ (k + 1) (Nat.min_le_right _ _) hs _ hm1,
            h1 _ k (Nat.min_le_right _ _) (by omega) _ hm0]
          rfl
        rw [hstep]
      · rw [dite_eq_right hs]
        have hm1 : min (k + 1) s.val = s.val := Nat.min_eq_right (by omega)
        have hm0 : min k s.val = s.val := Nat.min_eq_right (by omega)
        congr 2
        have h1 : ∀ (a b : ℕ) (ha : a ≤ s.val) (hb : b ≤ s.val), a = b →
            flagIndexMap m d s.val (le_of_lt s.isLt) a ha p =
            flagIndexMap m d s.val (le_of_lt s.isLt) b hb p := by
          rintro a _ _ _ rfl; rfl
        exact congrArg Fin.val (h1 _ _ _ _ (hm0.trans hm1.symm))
  have hfinal_A :
      (fun (s : Fin m) (p : Fin (2 ^ s.val)) =>
        decide ((flagIndexMap m d s.val (le_of_lt s.isLt) (min (m - 1) s.val)
          (Nat.min_le_right _ _) p).val = 0)) =
      (fun (s : Fin m) (p : Fin (2 ^ s.val)) =>
        decide (p = prefixValFin m d s.val (le_of_lt s.isLt))) := by
    funext s p
    have hmin : min (m - 1) s.val = s.val := Nat.min_eq_right (by omega)
    have h1 : ∀ (a b : ℕ) (ha : a ≤ s.val) (hb : b ≤ s.val), a = b →
        flagIndexMap m d s.val (le_of_lt s.isLt) a ha p =
        flagIndexMap m d s.val (le_of_lt s.isLt) b hb p := by
      rintro a _ _ _ rfl; rfl
    rw [h1 _ s.val _ le_rfl hmin]
    have hiff : (flagIndexMap m d s.val (le_of_lt s.isLt) s.val le_rfl p).val = 0 ↔
        p = prefixValFin m d s.val (le_of_lt s.isLt) := by
      rw [← flagIndexMap_eq_zero_iff m d s.val (le_of_lt s.isLt) p]
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    exact decide_eq_decide.mpr hiff
  rw [flagCircuit, SpacetimeCircuit.eval_append, SpacetimeCircuit.eval_append,
    SpacetimeCircuit.eval_append, eval_flagInitX_ket, eval_flagCopy_ket, hloop (m - 1) le_rfl,
    hfinal_A]
  have huncopy := congrArg (flagCopyInv m).eval
    (eval_flagCopy_ket m d (fun s p => decide (p = prefixValFin m d s.val (le_of_lt s.isLt))))
  rw [eval_flagCopyInv_flagCopy] at huncopy
  exact huncopy.symm

end Papers.arxiv_2303_02131
