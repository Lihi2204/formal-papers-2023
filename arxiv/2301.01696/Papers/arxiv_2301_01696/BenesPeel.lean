module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.BenesRouter
public import Papers.arxiv_2301_01696.BenesPlan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Greedy Regular Padding and Finite-Domain Matching Peeling for Beneš Routing

Given a fixed pattern graph `Q` equipped with a `BenesRouter Q d` (`N = 2 ^ d` input/output ports),
this module provides:
1. Finite-domain permutation and Beneš edge-mask lookup (`pickPermWithEdges`), automatically
   polynomial-time via `ComputableInPolyTime.of_finite`.
2. Greedy `D`-regular bipartite padding (`padMatrix`) of any flattened `N × N` multiplicity table
   with row/column sums `≤ D`.
3. Iterative matching peeling (`peelMatchings`) via `exists_perm_of_regular_bipartite`, together
   with polynomial-time computability and constant encoding-length growth per round.
-/

public section

open Turing.MultiTapeTM Cslib.Complexity

namespace Papers.arxiv_2301_01696

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### 1. Finite-Domain Permutation + Edge-Mask Lookup -/

/-- Fixed-length bit vector subtype (finite domain for fixed `k`). -/
abbrev BoolVec (k : ℕ) := {bs : List Bool // bs.length = k}

/-- Identity encoding of `BoolVec k` as its underlying `List Bool`. -/
def encBoolVec (k : ℕ) : BoolVec k ↪ List Bool :=
  ⟨Subtype.val, Subtype.val_injective⟩

instance instFiniteBoolVec (k : ℕ) : Finite (BoolVec k) := by
  refine Finite.of_injective
    (fun v : BoolVec k => fun i : Fin k => v.1[i.1]'(by rw [v.2]; exact i.2)) ?_
  intro v₁ v₂ hEq
  apply Subtype.ext
  refine List.ext_getElem (v₁.2.trans v₂.2.symm) fun i hi₁ hi₂ => ?_
  have := congrFun hEq ⟨i, v₁.2 ▸ hi₁⟩
  simpa using this

/-- Whether edge index `ei` of `Q.edgeList` occurs as a consecutive pair along path `p`. -/
@[expose]
def edgeOnPath (Q : Graph) (p : List ℕ) (ei : ℕ) : Bool :=
  let e := Q.edgeList.getD ei (0, 0)
  (List.range (p.length - 1)).any fun i =>
    let u := p.getD i 0
    let v := p.getD (i + 1) 0
    (u == e.1 && v == e.2) || (u == e.2 && v == e.1)

theorem edgeOnPath_def (Q : Graph) (p : List ℕ) (ei : ℕ) :
    edgeOnPath Q p ei = (
      let e := Q.edgeList.getD ei (0, 0)
      (List.range (p.length - 1)).any fun i =>
        let u := p.getD i 0
        let v := p.getD (i + 1) 0
        (u == e.1 && v == e.2) || (u == e.2 && v == e.1)) := rfl

/-- Whether edge index `ei` of `Q.edgeList` occurs on some routing path of `π` in `R`. -/
@[expose]
def edgeOnAnyPath {Q : Graph} {d : ℕ} (R : BenesRouter Q d) (π : Equiv.Perm (Fin (2 ^ d)))
    (ei : ℕ) : Bool :=
  (List.range (2 ^ d)).any fun a =>
    if h : a < 2 ^ d then edgeOnPath Q (R.routePaths π ⟨a, h⟩) ei else false

theorem edgeOnAnyPath_def {Q : Graph} {d : ℕ} (R : BenesRouter Q d) (π : Equiv.Perm (Fin (2 ^ d)))
    (ei : ℕ) :
    edgeOnAnyPath R π ei = (
      (List.range (2 ^ d)).any fun a =>
        if h : a < 2 ^ d then edgeOnPath Q (R.routePaths π ⟨a, h⟩) ei else false) := rfl

/-- Given a `BoolVec (2^d * 2^d)` adjacency indicator on `Fin (2^d) × Fin (2^d)`, return a
permutation `π` (either one supported on `adj` if one exists, else `1`). -/
noncomputable def pickPermFun (d : ℕ) (adj : BoolVec (2 ^ d * 2 ^ d)) :
    Equiv.Perm (Fin (2 ^ d)) := by
  classical
  exact if h : ∃ π : Equiv.Perm (Fin (2 ^ d)),
      ∀ a : Fin (2 ^ d), adj.1.getD (a.1 * 2 ^ d + (π a).1) false = true
    then h.choose
    else 1

theorem pickPermFun_spec {d : ℕ} (adj : BoolVec (2 ^ d * 2 ^ d))
    (h : ∃ π : Equiv.Perm (Fin (2 ^ d)),
      ∀ a : Fin (2 ^ d), adj.1.getD (a.1 * 2 ^ d + (π a).1) false = true) :
    ∀ a : Fin (2 ^ d), adj.1.getD (a.1 * 2 ^ d + (pickPermFun d adj a).1) false = true := by
  classical
  unfold pickPermFun
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- Concrete finite-domain output `(permList, edgeMask)` for one peeling round. -/
noncomputable def pickPermWithEdges (Q : Graph) (d : ℕ) (R : BenesRouter Q d)
    (adj : BoolVec (2 ^ d * 2 ^ d)) : List ℕ × List Bool :=
  let π := pickPermFun d adj
  let permList := (List.range (2 ^ d)).map fun a =>
    if h : a < 2 ^ d then (π ⟨a, h⟩).1 else 0
  let edgeMask := (List.range Q.edgeList.length).map fun ei => edgeOnAnyPath R π ei
  (permList, edgeMask)

theorem computableInPolyTime_pickPermWithEdges (Q : Graph) (d : ℕ) (R : BenesRouter Q d) :
    ComputableInPolyTime (pickPermWithEdges Q d R) (encBoolVec (2 ^ d * 2 ^ d))
      (encPair (encList encUnary) encBits) :=
  ComputableInPolyTime.of_finite _

theorem pickPermWithEdges_fst_length (Q : Graph) (d : ℕ) (R : BenesRouter Q d)
    (adj : BoolVec (2 ^ d * 2 ^ d)) :
    (pickPermWithEdges Q d R adj).1.length = 2 ^ d := by
  simp [pickPermWithEdges]

theorem pickPermWithEdges_fst_getD (Q : Graph) (d : ℕ) (R : BenesRouter Q d)
    (adj : BoolVec (2 ^ d * 2 ^ d)) (a : Fin (2 ^ d)) :
    (pickPermWithEdges Q d R adj).1.getD a.1 0 = (pickPermFun d adj a).1 := by
  unfold pickPermWithEdges
  rw [getD_eq_getElem _ _ (by simp [a.2])]
  simp [a.2]

theorem pickPermWithEdges_snd_length (Q : Graph) (d : ℕ) (R : BenesRouter Q d)
    (adj : BoolVec (2 ^ d * 2 ^ d)) :
    (pickPermWithEdges Q d R adj).2.length = Q.edgeList.length := by
  simp [pickPermWithEdges]

/-! ### 2. Regular Bipartite Padding and Matching Peeling -/

/-- Row sum of a flattened `N × N` matrix `m` at row `a`. -/
@[expose]
def matRowSum (N : ℕ) (m : List ℕ) (a : ℕ) : ℕ :=
  ((List.range N).map fun b => m.getD (a * N + b) 0).sum

theorem matRowSum_def (N : ℕ) (m : List ℕ) (a : ℕ) :
    matRowSum N m a = (((List.range N).map fun b => m.getD (a * N + b) 0).sum) := rfl

/-- Column sum of a flattened `N × N` matrix `m` at column `b`. -/
@[expose]
def matColSum (N : ℕ) (m : List ℕ) (b : ℕ) : ℕ :=
  ((List.range N).map fun a => m.getD (a * N + b) 0).sum

theorem matColSum_def (N : ℕ) (m : List ℕ) (b : ℕ) :
    matColSum N m b = (((List.range N).map fun a => m.getD (a * N + b) 0).sum) := rfl

/-- Add `δ` to entry `idx` of a flattened matrix `m` of length `N * N`. -/
@[expose]
def matAddAt (N : ℕ) (m : List ℕ) (idx δ : ℕ) : List ℕ :=
  (List.range (N * N)).map fun k => if k == idx then m.getD k 0 + δ else m.getD k 0

/-- Single greedy padding step at cell `idx < N * N` targeting degree `D`. -/
@[expose]
def padMatrixStep (N D : ℕ) (m : List ℕ) (idx : ℕ) : List ℕ :=
  let a := idx / N
  let b := idx % N
  let rDef := D - matRowSum N m a
  let cDef := D - matColSum N m b
  matAddAt N m idx (min rDef cDef)

/-- Greedy `D`-regular padding over `idx = 0, ..., k - 1`. -/
@[expose]
def padMatrixAux (N D : ℕ) : ℕ → List ℕ → List ℕ
  | 0, m => m
  | k + 1, m => padMatrixStep N D (padMatrixAux N D k m) k

/-- Full greedy `D`-regular padding of a flattened `N × N` matrix. -/
@[expose]
def padMatrix (N D : ℕ) (m : List ℕ) : List ℕ :=
  padMatrixAux N D (N * N) m

theorem list_sum_map_eq_fin_sum {N : ℕ} (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i : Fin N, f i.1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem matAddAt_getD {N : ℕ} (m : List ℕ) {idx k : ℕ} (hk : k < N * N) (δ : ℕ) :
    (matAddAt N m idx δ).getD k 0 = if k = idx then m.getD k 0 + δ else m.getD k 0 := by
  unfold matAddAt
  rw [getD_eq_getElem _ _ (by simp [hk])]
  simp

private theorem matRowSum_matAddAt {N : ℕ} (hN : 0 < N) (m : List ℕ) {idx a : ℕ}
    (_hidx : idx < N * N) (ha : a < N) (δ : ℕ) :
    matRowSum N (matAddAt N m idx δ) a =
      matRowSum N m a + if a = idx / N then δ else 0 := by
  unfold matRowSum
  rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
  have hterm : ∀ b : Fin N, (matAddAt N m idx δ).getD (a * N + b.1) 0 =
      m.getD (a * N + b.1) 0 + if a * N + b.1 = idx then δ else 0 := fun b => by
    have hlt : a * N + b.1 < N * N := by have := b.2; nlinarith
    rw [matAddAt_getD m hlt δ]
    split_ifs <;> omega
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  by_cases heq : a = idx / N
  · subst heq
    have hmod : idx % N < N := Nat.mod_lt _ hN
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ⟨idx % N, hmod⟩]
    · have hdm : idx / N * N + idx % N = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx N
      simp only [hdm, ↓reduceIte]
    · intro b _ hb
      have hne : idx / N * N + b.1 ≠ idx := by
        intro h
        apply hb; apply Fin.ext
        have := congrArg (· % N) h
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2] at this
        exact this
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : a * N + b.1 ≠ idx := by
      intro h
      have hdiv := congrArg (· / N) h
      have h1 : (a * N + b.1) / N = a := by
        rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt b.2, Nat.add_zero]
      exact heq (h1 ▸ hdiv)
    simp only [hne, ↓reduceIte]

private theorem matColSum_matAddAt {N : ℕ} (hN : 0 < N) (m : List ℕ) {idx b : ℕ}
    (hidx : idx < N * N) (hb : b < N) (δ : ℕ) :
    matColSum N (matAddAt N m idx δ) b =
      matColSum N m b + if b = idx % N then δ else 0 := by
  unfold matColSum
  rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
  have hterm : ∀ a : Fin N, (matAddAt N m idx δ).getD (a.1 * N + b) 0 =
      m.getD (a.1 * N + b) 0 + if a.1 * N + b = idx then δ else 0 := fun a => by
    have hlt : a.1 * N + b < N * N := by have := a.2; nlinarith
    rw [matAddAt_getD m hlt δ]
    split_ifs <;> omega
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  by_cases heq : b = idx % N
  · subst heq
    have hdiv : idx / N < N := Nat.div_lt_of_lt_mul (by linarith)
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ⟨idx / N, hdiv⟩]
    · have hdm : idx / N * N + idx % N = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx N
      simp only [hdm, ↓reduceIte]
    · intro a _ ha
      have hne : a.1 * N + idx % N ≠ idx := by
        intro h
        apply ha; apply Fin.ext
        have := congrArg (· / N) h
        have h1 : (a.1 * N + idx % N) / N = a.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt (Nat.mod_lt _ hN), Nat.add_zero]
        exact h1 ▸ this
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : a.1 * N + b ≠ idx := by
      intro h
      have hmod := congrArg (· % N) h
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb] at hmod
      exact heq hmod
    simp only [hne, ↓reduceIte]

private theorem padMatrixAux_props {N D : ℕ} (hN : 0 < N) (m : List ℕ)
    (hrow : ∀ a < N, matRowSum N m a ≤ D) (hcol : ∀ b < N, matColSum N m b ≤ D)
    {k : ℕ} (hk : k ≤ N * N) :
    (∀ idx < N * N, m.getD idx 0 ≤ (padMatrixAux N D k m).getD idx 0) ∧
    (∀ a < N, matRowSum N (padMatrixAux N D k m) a ≤ D) ∧
    (∀ b < N, matColSum N (padMatrixAux N D k m) b ≤ D) ∧
    (∀ idx < k, matRowSum N (padMatrixAux N D k m) (idx / N) = D ∨
      matColSum N (padMatrixAux N D k m) (idx % N) = D) := by
  induction k with
  | zero =>
    exact ⟨fun _ _ => le_rfl, hrow, hcol, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨hge, hr, hc, hsat⟩ := ih (by omega)
    set prev := padMatrixAux N D k m
    have hklt : k < N * N := by omega
    have hmono : ∀ idx < N * N, prev.getD idx 0 ≤ (padMatrixStep N D prev k).getD idx 0 := by
      intro idx hidx
      unfold padMatrixStep
      rw [matAddAt_getD prev hidx]
      split_ifs <;> omega
    have hr_step : ∀ a < N, matRowSum N (padMatrixStep N D prev k) a =
        matRowSum N prev a +
          if a = k / N then min (D - matRowSum N prev (k / N)) (D - matColSum N prev (k % N))
          else 0 := fun a ha => matRowSum_matAddAt hN prev hklt ha _
    have hc_step : ∀ b < N, matColSum N (padMatrixStep N D prev k) b =
        matColSum N prev b +
          if b = k % N then min (D - matRowSum N prev (k / N)) (D - matColSum N prev (k % N))
          else 0 := fun b hb => matColSum_matAddAt hN prev hklt hb _
    have hk_div : k / N < N := Nat.div_lt_of_lt_mul (by linarith)
    have hk_mod : k % N < N := Nat.mod_lt _ hN
    have hr_le : ∀ a < N, matRowSum N (padMatrixStep N D prev k) a ≤ D := fun a ha => by
      rw [hr_step a ha]
      have := hr a ha
      split_ifs with heq
      · subst heq
        have := Nat.min_le_left (D - matRowSum N prev (k / N)) (D - matColSum N prev (k % N))
        omega
      · omega
    have hc_le : ∀ b < N, matColSum N (padMatrixStep N D prev k) b ≤ D := fun b hb => by
      rw [hc_step b hb]
      have := hc b hb
      split_ifs with heq
      · subst heq
        have := Nat.min_le_right (D - matRowSum N prev (k / N)) (D - matColSum N prev (k % N))
        omega
      · omega
    refine ⟨fun idx hidx => (hge idx hidx).trans (hmono idx hidx), hr_le, hc_le, ?_⟩
    intro idx hidx
    dsimp only [padMatrixAux]
    by_cases hlt : idx < k
    · rcases hsat idx hlt with h1 | h2
      · left
        have h1' : matRowSum N prev (idx / N) ≤
            matRowSum N (padMatrixStep N D prev k) (idx / N) := by
          rw [hr_step _ (Nat.div_lt_of_lt_mul (by linarith))]; omega
        have h2' : matRowSum N (padMatrixStep N D prev k) (idx / N) ≤ D :=
          hr_le (idx / N) (Nat.div_lt_of_lt_mul (by linarith))
        change matRowSum N (padMatrixStep N D prev k) (idx / N) = D; omega
      · right
        have h1' : matColSum N prev (idx % N) ≤
            matColSum N (padMatrixStep N D prev k) (idx % N) := by
          rw [hc_step _ (Nat.mod_lt _ hN)]; omega
        have h2' : matColSum N (padMatrixStep N D prev k) (idx % N) ≤ D :=
          hc_le (idx % N) (Nat.mod_lt _ hN)
        change matColSum N (padMatrixStep N D prev k) (idx % N) = D; omega
    · have hEq : idx = k := by omega
      subst idx
      have hrk := hr (k / N) hk_div
      have hck := hc (k % N) hk_mod
      by_cases hcmp : D - matRowSum N prev (k / N) ≤ D - matColSum N prev (k % N)
      · left
        rw [hr_step (k / N) hk_div]
        simp only [↓reduceIte, Nat.min_eq_left hcmp]; omega
      · right
        rw [hc_step (k % N) hk_mod]
        have hcmp' : D - matColSum N prev (k % N) ≤ D - matRowSum N prev (k / N) := by omega
        simp only [↓reduceIte, Nat.min_eq_right hcmp']
        omega

theorem padMatrix_ge {N D : ℕ} (hN : 0 < N) (m : List ℕ)
    (hrow : ∀ a < N, matRowSum N m a ≤ D) (hcol : ∀ b < N, matColSum N m b ≤ D)
    {idx : ℕ} (hidx : idx < N * N) :
    m.getD idx 0 ≤ (padMatrix N D m).getD idx 0 :=
  (padMatrixAux_props hN m hrow hcol le_rfl).1 idx hidx

theorem padMatrix_regular {N D : ℕ} (hN : 0 < N) (m : List ℕ)
    (hrow : ∀ a < N, matRowSum N m a ≤ D) (hcol : ∀ b < N, matColSum N m b ≤ D) :
    (∀ a < N, matRowSum N (padMatrix N D m) a = D) ∧
    (∀ b < N, matColSum N (padMatrix N D m) b = D) := by
  obtain ⟨_, hr, hc, hsat⟩ := padMatrixAux_props hN m hrow hcol le_rfl
  set P := padMatrix N D m
  have hsum_eq : ∑ a : Fin N, matRowSum N P a.1 = ∑ b : Fin N, matColSum N P b.1 := by
    simp only [matRowSum, matColSum, list_sum_map_eq_fin_sum]
    exact Finset.sum_comm
  have hno_both : ∀ a < N, ∀ b < N, matRowSum N P a = D ∨ matColSum N P b = D := fun a ha b hb => by
    have hidx : a * N + b < N * N := by nlinarith
    have h := hsat (a * N + b) hidx
    have hdiv : (a * N + b) / N = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : (a * N + b) % N = b := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    rwa [hdiv, hmod] at h
  have hrows : ∀ a < N, matRowSum N P a = D := by
    by_contra h
    push Not at h
    obtain ⟨a₀, ha₀, hne⟩ := h
    have hlt_a : matRowSum N P a₀ < D := lt_of_le_of_ne (hr a₀ ha₀) hne
    have hall_col : ∀ b < N, matColSum N P b = D := fun b hb =>
      (hno_both a₀ ha₀ b hb).resolve_left hne
    have hsum_col : ∑ b : Fin N, matColSum N P b.1 = N * D := by simp [hall_col]
    have hsum_row : ∑ a : Fin N, matRowSum N P a.1 < N * D := by
      have hle : ∑ a : Fin N, matRowSum N P a.1 < ∑ _a : Fin N, D :=
        Finset.sum_lt_sum (fun a _ => hr a.1 a.2) ⟨⟨a₀, ha₀⟩, Finset.mem_univ _, hlt_a⟩
      simpa using hle
    omega
  have hcols : ∀ b < N, matColSum N P b = D := by
    by_contra h
    push Not at h
    obtain ⟨b₀, hb₀, hne⟩ := h
    have hlt_b : matColSum N P b₀ < D := lt_of_le_of_ne (hc b₀ hb₀) hne
    have hsum_row : ∑ a : Fin N, matRowSum N P a.1 = N * D := by simp [hrows]
    have hsum_col : ∑ b : Fin N, matColSum N P b.1 < N * D := by
      have hle : ∑ b : Fin N, matColSum N P b.1 < ∑ _b : Fin N, D :=
        Finset.sum_lt_sum (fun b _ => hc b.1 b.2) ⟨⟨b₀, hb₀⟩, Finset.mem_univ _, hlt_b⟩
      simpa using hle
    omega
  exact ⟨hrows, hcols⟩

/-- Build the `BoolVec (2^d * 2^d)` positive-multiplicity indicator of a flattened matrix `m`. -/
@[expose]
def matSupport (d : ℕ) (m : List ℕ) : BoolVec (2 ^ d * 2 ^ d) :=
  ⟨(List.range (2 ^ d * 2 ^ d)).map fun k => decide (0 < m.getD k 0), by simp⟩

/-- Single matching-peeling step on `(remainingMult, peeledRounds)`. -/
@[expose]
noncomputable def peelStep (Q : Graph) (d : ℕ) (R : BenesRouter Q d)
    (st : List ℕ × List (List ℕ × List Bool)) (_ : ℕ) :
    List ℕ × List (List ℕ × List Bool) :=
  let N := 2 ^ d
  let res := pickPermWithEdges Q d R (matSupport d st.1)
  let newMult := (List.range (N * N)).map fun k =>
    if res.1.getD (k / N) N == k % N then st.1.getD k 0 - 1 else st.1.getD k 0
  (newMult, res :: st.2)

/-- Peel `D` perfect matchings (with Beneš edge masks) from a flattened `2^d × 2^d` matrix `m`. -/
@[expose]
noncomputable def peelMatchings (Q : Graph) (d : ℕ) (R : BenesRouter Q d)
    (D : ℕ) (m : List ℕ) : List (List ℕ × List Bool) :=
  ((List.range D).foldl (peelStep Q d R) (m, [])).2

theorem peelFold_spec (Q : Graph) (d : ℕ) (R : BenesRouter Q d) (D : ℕ) :
    ∀ (m : List ℕ),
      (∀ a < 2 ^ d, matRowSum (2 ^ d) m a = D) →
      (∀ b < 2 ^ d, matColSum (2 ^ d) m b = D) →
      let st := (List.range D).foldl (peelStep Q d R) (m, [])
      st.2.length = D ∧
      (∀ t < D, ∃ π : Equiv.Perm (Fin (2 ^ d)),
        st.2.getD t ([], []) =
          ((List.range (2 ^ d)).map (fun a => if h : a < 2 ^ d then (π ⟨a, h⟩).1 else 0),
           (List.range Q.edgeList.length).map (fun ei => edgeOnAnyPath R π ei))) ∧
      (∀ a : Fin (2 ^ d), ∀ b : Fin (2 ^ d),
        ((List.range D).filter fun t =>
            (st.2.getD t ([], [])).1.getD a.1 (2 ^ d) == b.1).length =
          m.getD (a.1 * 2 ^ d + b.1) 0) := by
  induction D with
  | zero =>
    intro m hr _
    simp only [List.range_zero, List.foldl_nil, List.length_nil, Nat.not_lt_zero, false_implies,
      implies_true, List.filter_nil, true_and]
    intro a b
    have h0 := hr a.1 a.2
    unfold matRowSum at h0
    rw [list_sum_map_eq_fin_sum, Finset.sum_eq_zero_iff] at h0
    exact (h0 b (Finset.mem_univ _)).symm
  | succ D ih =>
    intro m hr hc
    have hN : 0 < 2 ^ d := Nat.two_pow_pos d
    have hreg : ∃ π : Equiv.Perm (Fin (2 ^ d)),
        ∀ a : Fin (2 ^ d), (matSupport d m).1.getD (a.1 * 2 ^ d + (π a).1) false = true := by
      have hm_row : ∀ a : Fin (2 ^ d), ∑ b : Fin (2 ^ d), m.getD (a.1 * 2 ^ d + b.1) 0 = D + 1 :=
        fun a => by simpa [matRowSum, list_sum_map_eq_fin_sum] using hr a.1 a.2
      have hm_col : ∀ b : Fin (2 ^ d), ∑ a : Fin (2 ^ d), m.getD (a.1 * 2 ^ d + b.1) 0 = D + 1 :=
        fun b => by simpa [matColSum, list_sum_map_eq_fin_sum] using hc b.1 b.2
      obtain ⟨π, hπ⟩ := exists_perm_of_regular_bipartite (by omega : 1 ≤ D + 1)
        (fun a b => m.getD (a.1 * 2 ^ d + b.1) 0) hm_row hm_col
      refine ⟨π, fun a => ?_⟩
      unfold matSupport
      have hlt : a.1 * 2 ^ d + (π a).1 < 2 ^ d * 2 ^ d := by
        have := a.2; have := (π a).2; nlinarith
      rw [getD_eq_getElem _ _ (by simp [hlt])]
      simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq]
      exact hπ a
    set π₀ := pickPermFun d (matSupport d m)
    have hπ₀_pos : ∀ a : Fin (2 ^ d), 0 < m.getD (a.1 * 2 ^ d + (π₀ a).1) 0 := fun a => by
      have hlt : a.1 * 2 ^ d + (π₀ a).1 < 2 ^ d * 2 ^ d := by
        have := a.2; have := (π₀ a).2; nlinarith
      have hs : (matSupport d m).1.getD (a.1 * 2 ^ d + (π₀ a).1) false = true :=
        pickPermFun_spec (matSupport d m) hreg a
      rw [getD_eq_getElem _ _ (by simp [matSupport, hlt])] at hs
      simpa [matSupport] using hs
    set res₀ := pickPermWithEdges Q d R (matSupport d m)
    set m' := (peelStep Q d R (m, []) 0).1
    have hres₀_getD : ∀ a : Fin (2 ^ d), res₀.1.getD a.1 (2 ^ d) = (π₀ a).1 := fun a => by
      have hlen := pickPermWithEdges_fst_length Q d R (matSupport d m)
      have h1 := pickPermWithEdges_fst_getD Q d R (matSupport d m) a
      dsimp only [res₀]
      rw [getD_eq_getElem _ _ (by omega)] at h1 ⊢
      exact h1
    have hm'_getD : ∀ a b : Fin (2 ^ d),
        m'.getD (a.1 * 2 ^ d + b.1) 0 =
          if π₀ a = b then m.getD (a.1 * 2 ^ d + b.1) 0 - 1
          else m.getD (a.1 * 2 ^ d + b.1) 0 := fun a b => by
      have hlt : a.1 * 2 ^ d + b.1 < 2 ^ d * 2 ^ d := by
        have := a.2; have := b.2; nlinarith
      have hdiv : (a.1 * 2 ^ d + b.1) / 2 ^ d = a.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt b.2, Nat.add_zero]
      have hmod : (a.1 * 2 ^ d + b.1) % 2 ^ d = b.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.2]
      dsimp only [m', peelStep]
      rw [getD_eq_getElem _ _ (by simp [hlt])]
      simp only [List.getElem_map, List.getElem_range, hdiv, hmod]
      rw [show (pickPermWithEdges Q d R (matSupport d m)).1.getD a.1 (2 ^ d) = (π₀ a).1 from
        hres₀_getD a]
      by_cases hEq : π₀ a = b
      · simp only [hEq, beq_self_eq_true, ↓reduceIte]
      · have hne : ((π₀ a).1 == b.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hEq)
        simp only [hEq, hne, Bool.false_eq_true, ↓reduceIte]
    have hm'_row : ∀ a < 2 ^ d, matRowSum (2 ^ d) m' a = D := fun a ha => by
      let af : Fin (2 ^ d) := ⟨a, ha⟩
      have h1 : matRowSum (2 ^ d) m' a + 1 = matRowSum (2 ^ d) m a := by
        unfold matRowSum
        rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
        have hsplit : ∑ b : Fin (2 ^ d), m.getD (a * 2 ^ d + b.1) 0 =
            ∑ b : Fin (2 ^ d),
              (m'.getD (a * 2 ^ d + b.1) 0 + if π₀ af = b then 1 else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hm'_getD af b]
          dsimp only [af]
          split_ifs with hEq
          · subst hEq; have := hπ₀_pos af; dsimp only [af] at this; omega
          · omega
        rw [hsplit, Finset.sum_add_distrib]
        congr 1; simp
      have := hr a ha; omega
    have hm'_col : ∀ b < 2 ^ d, matColSum (2 ^ d) m' b = D := fun b hb => by
      let bf : Fin (2 ^ d) := ⟨b, hb⟩
      have h1 : matColSum (2 ^ d) m' b + 1 = matColSum (2 ^ d) m b := by
        unfold matColSum
        rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
        have hsplit : ∑ a : Fin (2 ^ d), m.getD (a.1 * 2 ^ d + b) 0 =
            ∑ a : Fin (2 ^ d),
              (m'.getD (a.1 * 2 ^ d + b) 0 + if π₀ a = bf then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hm'_getD a bf]
          dsimp only [bf]
          split_ifs with hEq
          · have := hπ₀_pos a; rw [hEq] at this; dsimp only [bf] at this; omega
          · omega
        rw [hsplit, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single (π₀.symm bf)]
        · simp
        · intro a _ ha
          have hne : π₀ a ≠ bf := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      have := hc b hb; omega
    have hfold_shift : ∀ (l : List ℕ) (mu : List ℕ) (acc : List (List ℕ × List Bool)),
        (l.foldl (peelStep Q d R) (mu, acc)).2 =
          (l.foldl (peelStep Q d R) (mu, [])).2 ++ acc := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons x xs ih_l =>
        intro mu acc
        simp only [List.foldl_cons]
        have h1 := ih_l (peelStep Q d R (mu, acc) x).1 ((peelStep Q d R (mu, acc) x).2)
        have h2 := ih_l (peelStep Q d R (mu, []) x).1 ((peelStep Q d R (mu, []) x).2)
        have hmu : (peelStep Q d R (mu, acc) x).1 = (peelStep Q d R (mu, []) x).1 := rfl
        have hacc : (peelStep Q d R (mu, acc) x).2 =
            pickPermWithEdges Q d R (matSupport d mu) :: acc := rfl
        have hacc0 : (peelStep Q d R (mu, []) x).2 =
            [pickPermWithEdges Q d R (matSupport d mu)] := rfl
        rw [h1, h2, hmu, hacc, hacc0]
        simp [List.append_assoc]
    have hrange_eq : ∀ (k : ℕ) (s : List ℕ × List (List ℕ × List Bool)),
        (List.range k).foldl (peelStep Q d R) s =
          ((List.range k).map (· + 1)).foldl (peelStep Q d R) s := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih_k =>
        intro s
        rw [List.range_succ, List.map_append, List.foldl_append, List.foldl_append, ih_k]
        simp [peelStep]
    have hst2 : ((List.range (D + 1)).foldl (peelStep Q d R) (m, [])).2 =
        ((List.range D).foldl (peelStep Q d R) (m', [])).2 ++ [res₀] := by
      rw [List.range_succ_eq_map, List.foldl_cons, ← hrange_eq]
      exact hfold_shift (List.range D) m' [res₀]
    obtain ⟨hlen', hperm', hcnt'⟩ := ih m' hm'_row hm'_col
    set tail := ((List.range D).foldl (peelStep Q d R) (m', [])).2
    refine ⟨by rw [hst2, List.length_append, hlen']; simp, ?_, ?_⟩
    · intro t ht
      rw [hst2]
      by_cases hlt : t < D
      · have hget : (tail ++ [res₀]).getD t ([], []) = tail.getD t ([], []) := by
          rw [getD_eq_getElem _ _ (by simp [hlen']; omega),
            getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
        rw [hget]
        exact hperm' t hlt
      · have hEq : t = D := by omega
        subst t
        have hget : (tail ++ [res₀]).getD D ([], []) = res₀ := by
          rw [getD_eq_getElem _ _ (by simp [hlen']), List.getElem_append_right (by omega)]
          simp [hlen']
        rw [hget]
        exact ⟨π₀, rfl⟩
    · intro a b
      rw [hst2, List.range_succ, List.filter_append, List.length_append]
      have hfilt_left : ((List.range D).filter fun t =>
            ((tail ++ [res₀]).getD t ([], [])).1.getD a.1 (2 ^ d) == b.1) =
          ((List.range D).filter fun t =>
            (tail.getD t ([], [])).1.getD a.1 (2 ^ d) == b.1) := by
        refine List.filter_congr fun t ht => ?_
        have hlt := List.mem_range.mp ht
        rw [getD_eq_getElem (tail ++ [res₀]) ([], []) (by simp [hlen']; omega),
          getD_eq_getElem tail ([], []) (by omega), List.getElem_append_left (by omega)]
      rw [hfilt_left, hcnt' a b, hm'_getD a b]
      have hgetD : (tail ++ [res₀]).getD D ([], []) = res₀ := by
        rw [getD_eq_getElem _ _ (by simp [hlen']), List.getElem_append_right (by omega)]
        simp [hlen']
      simp only [List.filter_cons, List.filter_nil, hgetD, hres₀_getD a]
      by_cases hEq : π₀ a = b
      · simp only [hEq, beq_self_eq_true, ↓reduceIte, List.length_singleton]
        have := hπ₀_pos a; rw [hEq] at this; omega
      · have hne : ((π₀ a).1 == b.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hEq)
        simp only [hEq, hne, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]

/-! ### 3. Polynomial-Time Primitives for Padding and Peeling -/

theorem computableInPolyTime_listMapSumConst {γ : Type} {encIn : γ ↪ List Bool}
    (l : List ℕ) {f : γ → ℕ → ℕ}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encUnary) :
    ComputableInPolyTime (fun x => (l.map (f x)).sum) encIn encUnary := by
  induction l with
  | nil => simpa using ComputableInPolyTime.const (encIn := encIn) (encOut := encUnary) 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ComputableInPolyTime.unary_add' (hf a List.mem_cons_self)
      (ih fun i hi => hf i (List.mem_cons_of_mem _ hi))

theorem computableInPolyTime_bitsMapConst {γ : Type} {encIn : γ ↪ List Bool}
    (l : List ℕ) {f : γ → ℕ → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encBool) :
    ComputableInPolyTime (fun x => l.map (f x)) encIn encBits := by
  induction l with
  | nil => simpa using ComputableInPolyTime.const (encIn := encIn) (encOut := encBits) []
  | cons a t ih =>
    simp only [List.map_cons]
    exact ComputableInPolyTime.bitsCons (hf a List.mem_cons_self)
      (ih fun i hi => hf i (List.mem_cons_of_mem _ hi))

theorem computableInPolyTime_unaryMax {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encUnary := by
  have hcond := ComputableInPolyTime.unary_le' hf hg
  have hite := ComputableInPolyTime.ite hcond hg hf
  exact hite.of_enc_eq fun x => by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, max_eq_left (Nat.le_of_not_le h)]

theorem computableInPolyTime_unaryMin {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encUnary := by
  have hcond := ComputableInPolyTime.unary_le' hf hg
  have hite := ComputableInPolyTime.ite hcond hf hg
  exact hite.of_enc_eq fun x => by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, min_eq_right (Nat.le_of_not_le h)]

private theorem computableInPolyTime_matRowSum (N a : ℕ) :
    ComputableInPolyTime (fun m : List ℕ => matRowSum N m a) (encList encUnary) encUnary := by
  unfold matRowSum
  refine computableInPolyTime_listMapSumConst (List.range N) fun b _ => ?_
  exact ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.id' (encIn := encList encUnary))
    (ComputableInPolyTime.const (a * N + b)) 0

private theorem computableInPolyTime_matColSum (N b : ℕ) :
    ComputableInPolyTime (fun m : List ℕ => matColSum N m b) (encList encUnary) encUnary := by
  unfold matColSum
  refine computableInPolyTime_listMapSumConst (List.range N) fun a _ => ?_
  exact ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.id' (encIn := encList encUnary))
    (ComputableInPolyTime.const (a * N + b)) 0

private theorem computableInPolyTime_padMatrixStep (N idx : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => padMatrixStep N p.1 p.2 idx)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold padMatrixStep matAddAt
  have hD := ComputableInPolyTime.fst encUnary (encList encUnary)
  have hm := ComputableInPolyTime.snd encUnary (encList encUnary)
  have hrDef := ComputableInPolyTime.unary_sub' hD
    ((computableInPolyTime_matRowSum N (idx / N)).comp hm)
  have hcDef := ComputableInPolyTime.unary_sub' hD
    ((computableInPolyTime_matColSum N (idx % N)).comp hm)
  have hδ := computableInPolyTime_unaryMin hrDef hcDef
  refine ComputableInPolyTime.mapConst (List.range (N * N)) fun k _ => ?_
  have hget := ComputableInPolyTime.listGetDWithInput hm (ComputableInPolyTime.const k) 0
  by_cases hEq : k = idx
  · subst hEq
    simpa using ComputableInPolyTime.unary_add' hget hδ
  · have hne : (k == idx) = false := beq_false_of_ne hEq
    simpa [hne] using hget

theorem computableInPolyTime_padMatrixAux (N : ℕ) :
    ∀ k : ℕ, ComputableInPolyTime (fun p : ℕ × List ℕ => padMatrixAux N p.1 k p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary)
  | 0 => ComputableInPolyTime.snd encUnary (encList encUnary)
  | k + 1 =>
    (computableInPolyTime_padMatrixStep N k).comp
      ((ComputableInPolyTime.fst encUnary (encList encUnary)).prod
        (computableInPolyTime_padMatrixAux N k))

private theorem length_encList_unary_le_of_getD (l : List ℕ) (K : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k < K, f k ≤ l.getD k 0) :
    (encList encUnary ((List.range K).map f)).length ≤ (encList encUnary l).length + K := by
  have haux : ∀ (L : List ℕ) (n : ℕ) (g : ℕ → ℕ),
      (∀ k < n, g k ≤ L.getD k 0) →
      (encList encUnary ((List.range n).map g)).length ≤ (encList encUnary L).length + n := by
    intro L
    induction L with
    | nil =>
      intro n g hg
      have h0 : ∀ k ∈ List.range n, g k = 0 := fun k hk => by
        have := hg k (List.mem_range.mp hk); simpa using this
      have hle := length_encList_le encUnary ((List.range n).map g) (b := 0) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
        rw [h0 k hk]; rfl)
      simp only [List.length_map, List.length_range, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hle
      omega
    | cons x xs ih =>
      intro n g hg
      cases n with
      | zero =>
        change 0 ≤ _
        exact Nat.zero_le _
      | succ n =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, encList_cons, encList_cons,
          List.length_append, List.length_append, length_frame, length_frame]
        have h0 : (encUnary (g 0)).length ≤ (encUnary x).length := by
          have h := hg 0 (Nat.succ_pos n)
          change (List.replicate (g 0) true).length ≤ (List.replicate x true).length
          simpa using h
        have htail := ih n (fun k => g (k + 1)) (fun k hk => by
          have := hg (k + 1) (by omega)
          simpa using this)
        have hcomp : ((List.range n).map (g ∘ (· + 1))) =
            (List.range n).map (fun k => g (k + 1)) := rfl
        rw [hcomp]
        omega
  exact haux l K f hf

theorem computableInPolyTime_peelStep (Q : Graph) (d : ℕ) (R : BenesRouter Q d) :
    let encRes := encPair (encList encUnary) encBits
    let encSt := encPair (encList encUnary) (encList encRes)
    ComputableInPolyTime (fun p : (List ℕ × List (List ℕ × List Bool)) × ℕ =>
        peelStep Q d R p.1 p.2)
      (encPair encSt encUnary) encSt := by
  set N := 2 ^ d
  let encRes := encPair (encList encUnary) encBits
  let encSt := encPair (encList encUnary) (encList encRes)
  have hst := ComputableInPolyTime.fst encSt encUnary
  have hm := (ComputableInPolyTime.fst (encList encUnary) (encList encRes)).comp hst
  have hacc := (ComputableInPolyTime.snd (encList encUnary) (encList encRes)).comp hst
  have hsupp_bits : ComputableInPolyTime
      (fun p : (List ℕ × List (List ℕ × List Bool)) × ℕ => (matSupport d p.1.1).1)
      (encPair encSt encUnary) encBits := by
    unfold matSupport
    refine computableInPolyTime_bitsMapConst (List.range (N * N)) fun k _ => ?_
    have hget := ComputableInPolyTime.listGetDWithInput hm (ComputableInPolyTime.const k) 0
    exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hget
  have hsupp : ComputableInPolyTime
      (fun p : (List ℕ × List (List ℕ × List Bool)) × ℕ => matSupport d p.1.1)
      (encPair encSt encUnary) (encBoolVec (N * N)) :=
    hsupp_bits.of_enc_eq fun _ => rfl
  have hres : ComputableInPolyTime
      (fun p : (List ℕ × List (List ℕ × List Bool)) × ℕ =>
        pickPermWithEdges Q d R (matSupport d p.1.1))
      (encPair encSt encUnary) encRes :=
    (computableInPolyTime_pickPermWithEdges Q d R).comp hsupp
  have hres1 := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hres
  have hnewMult : ComputableInPolyTime
      (fun p : (List ℕ × List (List ℕ × List Bool)) × ℕ =>
        (peelStep Q d R p.1 p.2).1)
      (encPair encSt encUnary) (encList encUnary) := by
    unfold peelStep
    refine ComputableInPolyTime.mapConst (List.range (N * N)) fun k _ => ?_
    have hget := ComputableInPolyTime.listGetDWithInput hm (ComputableInPolyTime.const k) 0
    have hperm := ComputableInPolyTime.listGetDWithInput hres1
      (ComputableInPolyTime.const (k / N)) N
    have hcond := ComputableInPolyTime.unary_beq' hperm (ComputableInPolyTime.const (k % N))
    have hdec := ComputableInPolyTime.unary_sub' hget (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.ite hcond hdec hget
  have hnewAcc : ComputableInPolyTime
      (fun p : (List ℕ × List (List ℕ × List Bool)) × ℕ =>
        (peelStep Q d R p.1 p.2).2)
      (encPair encSt encUnary) (encList encRes) :=
    ComputableInPolyTime.cons' hres hacc
  exact hnewMult.prod hnewAcc

theorem peelStep_enc_growth (Q : Graph) (d : ℕ) (R : BenesRouter Q d) :
    let encRes := encPair (encList encUnary) encBits
    let encSt := encPair (encList encUnary) (encList encRes)
    ∃ growth : ℕ, ∀ st v,
      (encSt (peelStep Q d R st v)).length ≤ (encSt st).length + growth := by
  set N := 2 ^ d
  let encRes := encPair (encList encUnary) encBits
  let encSt := encPair (encList encUnary) (encList encRes)
  let C_res : ℕ := 2 * (N * (2 * N + 1)) + 1 + Q.edgeList.length
  refine ⟨2 * (N * N) + 2 * C_res + 1, fun st v => ?_⟩
  have hres_len : (encRes (pickPermWithEdges Q d R (matSupport d st.1))).length ≤ C_res := by
    have hp := length_encPair (pickPermWithEdges Q d R (matSupport d st.1))
      (enc₁ := encList encUnary) (enc₂ := encBits)
    have h1 : (encList encUnary (pickPermWithEdges Q d R (matSupport d st.1)).1).length ≤
        N * (2 * N + 1) := by
      have hle := length_encList_le encUnary (pickPermWithEdges Q d R (matSupport d st.1)).1
        (b := N) (fun a ha => by
          unfold pickPermWithEdges at ha
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
          have hi' : i < 2 ^ d := List.mem_range.mp hi
          simp only [hi', ↓reduceDIte]
          have hlt := (pickPermFun d (matSupport d st.1) ⟨i, hi'⟩).2
          change (List.replicate _ true).length ≤ N
          rw [List.length_replicate]
          omega)
      rwa [pickPermWithEdges_fst_length] at hle
    have h2 : (encBits (pickPermWithEdges Q d R (matSupport d st.1)).2).length =
        Q.edgeList.length := pickPermWithEdges_snd_length Q d R _
    dsimp only [encRes, C_res]
    omega
  have hmult_len : (encList encUnary (peelStep Q d R st v).1).length ≤
      (encList encUnary st.1).length + N * N := by
    unfold peelStep
    exact length_encList_unary_le_of_getD st.1 (N * N) _ fun k _ => by split_ifs <;> omega
  have hacc_len : (encList encRes (peelStep Q d R st v).2).length ≤
      (encList encRes st.2).length + (2 * C_res + 1) := by
    unfold peelStep
    dsimp only
    rw [encList_cons, List.length_append, length_frame]
    omega
  have hp1 := length_encPair (peelStep Q d R st v)
    (enc₁ := encList encUnary) (enc₂ := encList encRes)
  have hp2 := length_encPair st (enc₁ := encList encUnary) (enc₂ := encList encRes)
  dsimp only [encRes] at hp1 hp2 hacc_len
  omega

end Papers.arxiv_2301_01696
