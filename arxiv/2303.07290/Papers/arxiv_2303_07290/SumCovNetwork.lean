module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.Submodularity
public import CslibFrontier.Algorithms.Lean.GomoryHu.WeightedCut
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Flow Network for `Sum-k-DMC` and `Cov-k-DMC`

Layered capacitated flow network encoding `Sum-k-DMC` (`isSum = true`) and `Cov-k-DMC`
(`isSum = false`) on `N = k * n + 2` vertices, used to establish Theorems 1.1 and 3.13 of
Mark de Berg, Andrés López Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"*
(`arXiv:2303.07290`) unconditionally on the Word-RAM.

## Main definitions

* `Papers.arxiv_2303_07290.dmcN`, `dmcM1`, `dmcM2`, `dmcSrc`, `dmcSnk`, `dmcLayerV`,
  `layeredCap`, `extractLayerCut`, `embedLayerCuts`.

## Main results

* `Papers.arxiv_2303_07290.cutWeight_layeredCap_of_monotone`: exact cut-weight identity on
  monotone chains of `s`–`t` vertex cuts.
* `Papers.arxiv_2303_07290.layeredCap_minCut_optimal`: minimum `s*`–`t*` cuts of `layeredCap`
  extract globally optimal left-right ordered `k`-tuples for `Sum-k-DMC` and `Cov-k-DMC`.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.Lean.GomoryHu Cslib.WeightedCut

/-- Vertex count `N = k * n + 2` of the layered flow network. -/
@[expose] def dmcN (n k : ℕ) : ℕ := k * n + 2

/-- Edge weight `M₁ = k^2 n^2 + 1` enforcing minimum `s`–`t` cuts on every layer. -/
@[expose] def dmcM1 (n k : ℕ) : ℕ := k * k * n * n + 1

/-- Heavy weight `M₂ = k n^2 M₁ + k^2 n^2 + 1` enforcing terminal separation and monotonicity
`S_0 ⊆ S_1 ⊆ ⋯ ⊆ S_{k-1}`. -/
@[expose] def dmcM2 (n k : ℕ) : ℕ := k * n * n * dmcM1 n k + k * k * n * n + 1

/-- Super-source `s* = 0` in the layered network. -/
@[expose] def dmcSrc (n k : ℕ) : Fin (dmcN n k) := ⟨0, by unfold dmcN; omega⟩

/-- Super-sink `t* = k * n + 1` in the layered network. -/
@[expose] def dmcSnk (n k : ℕ) : Fin (dmcN n k) := ⟨k * n + 1, by unfold dmcN; omega⟩

private theorem mul_add_div_eq {i v n : ℕ} (hv : v < n) : (i * n + v) / n = i := by
  rw [mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hv), Nat.div_eq_of_lt hv, add_zero]

private theorem mul_add_mod_eq {i v n : ℕ} (hv : v < n) : (i * n + v) % n = v := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

/-- Vertex `(i, v)` mapped to `1 + i * n + v` in the layered network. -/
@[expose] def dmcLayerV {n k : ℕ} (i : Fin k) (v : Fin n) : Fin (dmcN n k) :=
  ⟨1 + i.1 * n + v.1, by
    unfold dmcN
    have hmul : i.1 * n + v.1 < k * n := by
      have hi : i.1 + 1 ≤ k := i.2
      nlinarith [v.2]
    omega⟩

/-- Coordinate `.val` of the super-source `dmcSrc n k`. -/
theorem dmcSrc_val (n k : ℕ) : (dmcSrc n k).1 = 0 := rfl

/-- Coordinate `.val` of the super-sink `dmcSnk n k`. -/
theorem dmcSnk_val (n k : ℕ) : (dmcSnk n k).1 = k * n + 1 := rfl

/-- Coordinate `.val` of the layered vertex `dmcLayerV i v`. -/
theorem dmcLayerV_val {n k : ℕ} (i : Fin k) (v : Fin n) :
    (dmcLayerV i v).1 = 1 + i.1 * n + v.1 := rfl

/-- Explicit size and penalty-weight formulas for the layered network parameters. -/
theorem dmcParams_eq (n k : ℕ) :
    dmcN n k = k * n + 2 ∧
    dmcM1 n k = k * k * n * n + 1 ∧
    dmcM2 n k = k * n * n * dmcM1 n k + k * k * n * n + 1 :=
  ⟨rfl, rfl, rfl⟩

theorem dmcSrc_ne_dmcSnk (n k : ℕ) : dmcSrc n k ≠ dmcSnk n k := by
  intro h
  have := congrArg Fin.val h
  dsimp [dmcSrc, dmcSnk] at this
  omega

theorem dmcLayerV_inj {n k : ℕ} {i₁ i₂ : Fin k} {v₁ v₂ : Fin n}
    (h : dmcLayerV i₁ v₁ = dmcLayerV i₂ v₂) : i₁ = i₂ ∧ v₁ = v₂ := by
  have hv : 1 + i₁.1 * n + v₁.1 = 1 + i₂.1 * n + v₂.1 := congrArg Fin.val h
  have h1 : i₁.1 * n + v₁.1 = i₂.1 * n + v₂.1 := by omega
  have hdiv : (i₁.1 * n + v₁.1) / n = (i₂.1 * n + v₂.1) / n := congrArg (· / n) h1
  have hmod : (i₁.1 * n + v₁.1) % n = (i₂.1 * n + v₂.1) % n := congrArg (· % n) h1
  rw [mul_add_div_eq v₁.2, mul_add_div_eq v₂.2] at hdiv
  rw [mul_add_mod_eq v₁.2, mul_add_mod_eq v₂.2] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

theorem dmcLayerV_ne_src {n k : ℕ} (i : Fin k) (v : Fin n) : dmcLayerV i v ≠ dmcSrc n k := by
  intro h; have := congrArg Fin.val h; dsimp [dmcLayerV, dmcSrc] at this; omega

theorem dmcLayerV_ne_snk {n k : ℕ} (i : Fin k) (v : Fin n) : dmcLayerV i v ≠ dmcSnk n k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [dmcLayerV, dmcSnk] at hv
  have hi : i.1 + 1 ≤ k := i.2
  nlinarith [v.2]

/-- Capacity matrix `W` of the layered flow network for `Sum-k-DMC` (`isSum = true`) or
`Cov-k-DMC` (`isSum = false`). -/
def layeredCap (isSum : Bool) {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (k : ℕ) (a b : Fin (dmcN n k)) : ℕ :=
  if a.1 = 0 then
    if 1 ≤ b.1 ∧ b.1 ≤ k * n then
      if _hn : 0 < n then
        if (b.1 - 1) % n = s.1 then dmcM2 n k else 0
      else 0
    else 0
  else if a.1 ≤ k * n then
    if hn : 0 < n then
      let i := (a.1 - 1) / n
      let u : Fin n := ⟨(a.1 - 1) % n, Nat.mod_lt _ hn⟩
      if b.1 = k * n + 1 then
        if u = t then dmcM2 n k else 0
      else if 1 ≤ b.1 ∧ b.1 ≤ k * n then
        let j := (b.1 - 1) / n
        let v : Fin n := ⟨(b.1 - 1) % n, Nat.mod_lt _ hn⟩
        if j = i + 1 ∧ u = v then dmcM2 n k
        else if G.Adj u v ∧ u ≠ v ∧ j = i then dmcM1 n k
        else if G.Adj u v ∧ u ≠ v ∧ (if isSum then i < j else j = i + 1) then 1
        else 0
      else 0
    else 0
  else 0

theorem layeredCap_src_layerV (isSum : Bool) {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) {k : ℕ} (i : Fin k) (v : Fin n) :
    layeredCap isSum G s t k (dmcSrc n k) (dmcLayerV i v) =
      if v = s then dmcM2 n k else 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt v.2
  have hlt : i.1 * n + v.1 < k * n := by have hi : i.1 + 1 ≤ k := i.2; nlinarith [v.2]
  have hmod : (1 + i.1 * n + v.1 - 1) % n = v.1 := by
    rw [show 1 + i.1 * n + v.1 - 1 = i.1 * n + v.1 by omega, mul_add_mod_eq v.2]
  have h1 : 1 ≤ 1 + i.1 * n + v.1 ∧ 1 + i.1 * n + v.1 ≤ k * n := by omega
  unfold layeredCap
  simp only [dmcSrc, dmcLayerV, ↓reduceIte, hn, ↓reduceDIte, h1, hmod]
  by_cases hvs : v = s
  · subst hvs; simp
  · have hne : v.1 ≠ s.1 := fun h => hvs (Fin.ext h)
    simp [hne, hvs]

theorem layeredCap_layerV_snk (isSum : Bool) {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) {k : ℕ} (i : Fin k) (v : Fin n) :
    layeredCap isSum G s t k (dmcLayerV i v) (dmcSnk n k) =
      if v = t then dmcM2 n k else 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt v.2
  have hlt : i.1 * n + v.1 < k * n := by have hi : i.1 + 1 ≤ k := i.2; nlinarith [v.2]
  have hmod : (1 + i.1 * n + v.1 - 1) % n = v.1 := by
    rw [show 1 + i.1 * n + v.1 - 1 = i.1 * n + v.1 by omega, mul_add_mod_eq v.2]
  have ha0 : ¬ (1 + i.1 * n + v.1 = 0) := by omega
  have hale : 1 + i.1 * n + v.1 ≤ k * n := by omega
  have hu : (⟨(1 + i.1 * n + v.1 - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = v := Fin.ext hmod
  unfold layeredCap
  simp only [dmcLayerV, dmcSnk, ha0, hale, hn, ↓reduceIte, ↓reduceDIte, hu]

theorem layeredCap_layerV_layerV (isSum : Bool) {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) {k : ℕ} (i j : Fin k) (u v : Fin n) :
    layeredCap isSum G s t k (dmcLayerV i u) (dmcLayerV j v) =
      if j.1 = i.1 + 1 ∧ u = v then dmcM2 n k
      else if G.Adj u v ∧ u ≠ v ∧ j.1 = i.1 then dmcM1 n k
      else if G.Adj u v ∧ u ≠ v ∧ (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1
      else 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt u.2
  have hlt1 : i.1 * n + u.1 < k * n := by have hi : i.1 + 1 ≤ k := i.2; nlinarith [u.2]
  have hlt2 : j.1 * n + v.1 < k * n := by have hj : j.1 + 1 ≤ k := j.2; nlinarith [v.2]
  have hdiv1 : (1 + i.1 * n + u.1 - 1) / n = i.1 := by
    rw [show 1 + i.1 * n + u.1 - 1 = i.1 * n + u.1 by omega, mul_add_div_eq u.2]
  have hmod1 : (1 + i.1 * n + u.1 - 1) % n = u.1 := by
    rw [show 1 + i.1 * n + u.1 - 1 = i.1 * n + u.1 by omega, mul_add_mod_eq u.2]
  have hdiv2 : (1 + j.1 * n + v.1 - 1) / n = j.1 := by
    rw [show 1 + j.1 * n + v.1 - 1 = j.1 * n + v.1 by omega, mul_add_div_eq v.2]
  have hmod2 : (1 + j.1 * n + v.1 - 1) % n = v.1 := by
    rw [show 1 + j.1 * n + v.1 - 1 = j.1 * n + v.1 by omega, mul_add_mod_eq v.2]
  have ha0 : ¬ (1 + i.1 * n + u.1 = 0) := by omega
  have hale : 1 + i.1 * n + u.1 ≤ k * n := by omega
  have hbt : ¬ (1 + j.1 * n + v.1 = k * n + 1) := by omega
  have hb : 1 ≤ 1 + j.1 * n + v.1 ∧ 1 + j.1 * n + v.1 ≤ k * n := by omega
  have hu : (⟨(1 + i.1 * n + u.1 - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = u := Fin.ext hmod1
  have hv : (⟨(1 + j.1 * n + v.1 - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = v := Fin.ext hmod2
  unfold layeredCap
  simp only [dmcLayerV, ha0, hale, hn, hbt, hb, and_self, ↓reduceIte, ↓reduceDIte, hdiv1, hdiv2,
    hu, hv]

theorem layeredCap_le_dmcM2 (isSum : Bool) {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (k : ℕ) (a b : Fin (dmcN n k)) :
    layeredCap isSum G s t k a b ≤ dmcM2 n k := by
  have h1 : dmcM1 n k ≤ dmcM2 n k := by
    unfold dmcM1 dmcM2
    by_cases hkn : k * n * n = 0
    · simp only [hkn, zero_mul, zero_add]
      have : k * k * n * n = 0 := by nlinarith
      omega
    · have : 1 ≤ k * n * n := Nat.pos_of_ne_zero hkn
      nlinarith
  have h2 : 1 ≤ dmcM2 n k := by unfold dmcM2; omega
  unfold layeredCap
  dsimp only
  split_ifs <;> omega

theorem layeredCap_src_src (isSum : Bool) {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) : layeredCap isSum G s t k (dmcSrc n k) (dmcSrc n k) = 0 := by
  unfold layeredCap; simp [dmcSrc]

theorem layeredCap_src_snk (isSum : Bool) {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) : layeredCap isSum G s t k (dmcSrc n k) (dmcSnk n k) = 0 := by
  unfold layeredCap; simp [dmcSrc, dmcSnk]

theorem layeredCap_snk_any (isSum : Bool) {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (b : Fin (dmcN n k)) : layeredCap isSum G s t k (dmcSnk n k) b = 0 := by
  unfold layeredCap; simp [dmcSnk]

theorem layeredCap_layerV_src (isSum : Bool) {n k : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (i : Fin k) (u : Fin n) :
    layeredCap isSum G s t k (dmcLayerV i u) (dmcSrc n k) = 0 := by
  unfold layeredCap; simp [dmcLayerV, dmcSrc]

/-- Extract the `i`-th layer vertex cut `S_i ⊆ Fin n` from a vertex set `T` of the layered
network. -/
def extractLayerCut {n k : ℕ} (T : Finset (Fin (dmcN n k))) (i : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun v => dmcLayerV i v ∈ T

theorem mem_extractLayerCut {n k : ℕ} {T : Finset (Fin (dmcN n k))} {i : Fin k} {v : Fin n} :
    v ∈ extractLayerCut T i ↔ dmcLayerV i v ∈ T := by
  simp [extractLayerCut]

/-- Embed a `k`-tuple of vertex sets `S_0, …, S_{k-1} ⊆ Fin n` into the layered network with
`s* ∈ T` and `t* ∉ T`. -/
def embedLayerCuts {n k : ℕ} (S : Fin k → Finset (Fin n)) : Finset (Fin (dmcN n k)) :=
  Finset.univ.filter fun x =>
    x = dmcSrc n k ∨ ∃ (i : Fin k) (v : Fin n), x = dmcLayerV i v ∧ v ∈ S i

theorem mem_embedLayerCuts_src {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    dmcSrc n k ∈ embedLayerCuts S := by
  simp [embedLayerCuts]

theorem notMem_embedLayerCuts_snk {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    dmcSnk n k ∉ embedLayerCuts S := by
  simp only [embedLayerCuts, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
    not_and]
  exact ⟨(dmcSrc_ne_dmcSnk n k).symm, fun i v h _ => (dmcLayerV_ne_snk i v) h.symm⟩

theorem mem_embedLayerCuts_layerV {n k : ℕ} (S : Fin k → Finset (Fin n)) (i : Fin k) (v : Fin n) :
    dmcLayerV i v ∈ embedLayerCuts S ↔ v ∈ S i := by
  simp only [embedLayerCuts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨i', v', heq, hv'⟩)
    · exact absurd h (dmcLayerV_ne_src i v)
    · obtain ⟨rfl, rfl⟩ := dmcLayerV_inj heq
      exact hv'
  · intro hv; exact Or.inr ⟨i, v, rfl, hv⟩

theorem eq_embedLayerCuts_extractLayerCut {n k : ℕ} {T : Finset (Fin (dmcN n k))}
    (hsrc : dmcSrc n k ∈ T) (hsnk : dmcSnk n k ∉ T) (hn : 0 < n) :
    T = embedLayerCuts (extractLayerCut T) := by
  ext x
  by_cases hx0 : x.1 = 0
  · have hx : x = dmcSrc n k := Fin.ext hx0
    subst hx; simp [hsrc, mem_embedLayerCuts_src]
  · by_cases hxt : x.1 = k * n + 1
    · have hx : x = dmcSnk n k := Fin.ext hxt
      subst hx; simp [hsnk, notMem_embedLayerCuts_snk]
    · have hlt : x.1 - 1 < k * n := by have := x.2; unfold dmcN at this; omega
      let i : Fin k := ⟨(x.1 - 1) / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let v : Fin n := ⟨(x.1 - 1) % n, Nat.mod_lt _ hn⟩
      have hx : x = dmcLayerV i v := Fin.ext (by
        dsimp [dmcLayerV, i, v]
        have := Nat.div_add_mod (x.1 - 1) n
        rw [mul_comm] at this
        omega)
      rw [hx, mem_embedLayerCuts_layerV]
      simp [extractLayerCut]

/-- Helper: every element of `Fin (dmcN n k)` is `dmcSrc`, `dmcSnk`, or `dmcLayerV i v`. -/
private theorem sum_fin_dmcN {n k : ℕ} (hn : 0 < n) (f : Fin (dmcN n k) → ℕ) :
    ∑ x : Fin (dmcN n k), f x =
      f (dmcSrc n k) + f (dmcSnk n k) + ∑ i : Fin k, ∑ v : Fin n, f (dmcLayerV i v) := by
  let e : (Bool ⊕ (Fin k × Fin n)) ≃ Fin (dmcN n k) :=
    { toFun := fun
        | Sum.inl false => dmcSrc n k
        | Sum.inl true => dmcSnk n k
        | Sum.inr (i, v) => dmcLayerV i v
      invFun := fun x =>
        if hx0 : x.1 = 0 then Sum.inl false
        else if hxt : x.1 = k * n + 1 then Sum.inl true
        else Sum.inr (⟨(x.1 - 1) / n, Nat.div_lt_of_lt_mul (by
          have hxlt := x.2; unfold dmcN at hxlt; rw [mul_comm]; omega)⟩,
          ⟨(x.1 - 1) % n, Nat.mod_lt _ hn⟩)
      left_inv := fun
        | Sum.inl false => by simp [dmcSrc]
        | Sum.inl true => by simp [dmcSnk]
        | Sum.inr (i, v) => by
          have hlt : i.1 * n + v.1 < k * n := by have hi : i.1 + 1 ≤ k := i.2; nlinarith [v.2]
          have h1 : ¬ (1 + i.1 * n + v.1 = 0) := by omega
          have h2 : ¬ (1 + i.1 * n + v.1 = k * n + 1) := by omega
          dsimp [dmcLayerV]
          simp only [h1, h2, ↓reduceDIte]
          congr 1; apply Prod.ext <;> apply Fin.ext
          · simp only [show 1 + i.1 * n + v.1 - 1 = i.1 * n + v.1 by omega, mul_add_div_eq v.2]
          · simp only [show 1 + i.1 * n + v.1 - 1 = i.1 * n + v.1 by omega, mul_add_mod_eq v.2]
      right_inv := fun x => by
        by_cases hx0 : x.1 = 0
        · simp only [hx0, ↓reduceDIte]; exact Fin.ext hx0.symm
        · by_cases hxt : x.1 = k * n + 1
          · simp only [hxt, ↓reduceDIte]; exact Fin.ext hxt.symm
          · simp only [hx0, hxt, ↓reduceDIte]
            apply Fin.ext
            dsimp [dmcLayerV]
            have := Nat.div_add_mod (x.1 - 1) n
            rw [mul_comm] at this
            omega }
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type]
  dsimp [e]
  omega

/-- Number of strictly ordered pairs `(i, j)` in a finset `I ⊆ Fin k` equals `I.card.choose 2`. -/
private theorem sum_lt_indicator_eq_choose_two {k : ℕ} (I : Finset (Fin k)) :
    (∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 ∧ i ∈ I ∧ j ∈ I then 1 else 0) =
      I.card.choose 2 := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hnot : m ∉ s := fun h => lt_irrefl m (hm m h)
    rw [Finset.card_insert_of_notMem hnot, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.add_comm _ (s.card.choose 2), ← ih]
    have hsplit : ∀ i j : Fin k,
        (if i.1 < j.1 ∧ i ∈ insert m s ∧ j ∈ insert m s then (1 : ℕ) else 0) =
        (if i.1 < j.1 ∧ i ∈ s ∧ j ∈ s then 1 else 0) +
        (if i ∈ s ∧ j = m then 1 else 0) := by
      intro i j
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases him : i = m <;>
        by_cases hjm : j = m
      · exact absurd (him ▸ hi) hnot
      · exact absurd (him ▸ hi) hnot
      · exact absurd (hjm ▸ hj) hnot
      · simp [hi, hj, him, hjm]
      · exact absurd (him ▸ hi) hnot
      · exact absurd (him ▸ hi) hnot
      · have hlt : i.1 < m.1 := hm i hi
        rw [hjm]; simp [hi, hlt, hnot]
      · simp [hi, hj, him, hjm]
      · exact absurd (hjm ▸ hj) hnot
      · have hlt : j.1 < m.1 := hm j hj
        have hnotlt : ¬ m.1 < j.1 := by omega
        rw [him]; simp [hj, hnotlt, hnot]
      · exact absurd (hjm ▸ hj) hnot
      · simp [hi, hj, him, hjm]
      · rw [him, hjm]; simp [hnot]
      · simp [hj, him, hjm]
      · simp [hi, him, hjm]
      · simp [hi, hj, him, hjm]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    have h1 : (∑ i : Fin k, ∑ j : Fin k, if i ∈ s ∧ j = m then (1 : ℕ) else 0) =
        ∑ i : Fin k, if i ∈ s then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [hi]
    rw [h1, ← Finset.card_filter]
    congr 1; ext i; simp

/-- For a contiguous interval `I = Finset.Icc a b` in `Fin k`, the number of adjacent pairs
`i, j ∈ I` with `j = i + 1` equals `I.card - 1`. -/
private theorem sum_succ_indicator_interval {k : ℕ} (I : Finset (Fin k))
    (hint : ∀ a b r : Fin k, a ∈ I → b ∈ I → a ≤ r → r ≤ b → r ∈ I) :
    (∑ i : Fin k, ∑ j : Fin k, if j.1 = i.1 + 1 ∧ i ∈ I ∧ j ∈ I then 1 else 0) =
      I.card - 1 := by
  by_cases hI : I.Nonempty
  · let a := I.min' hI
    let b := I.max' hI
    have ha : a ∈ I := Finset.min'_mem I hI
    have hb : b ∈ I := Finset.max'_mem I hI
    have hab : a ≤ b := Finset.min'_le I b hb
    have hI_eq : I = Finset.Icc a b := by
      ext r; rw [Finset.mem_Icc]
      exact ⟨fun hr => ⟨Finset.min'_le I r hr, Finset.le_max' I r hr⟩,
        fun ⟨h1, h2⟩ => hint a b r ha hb h1 h2⟩
    have hinner : ∀ i : Fin k,
        (∑ j : Fin k, if j.1 = i.1 + 1 ∧ i ∈ I ∧ j ∈ I then (1 : ℕ) else 0) =
        if a ≤ i ∧ i < b then 1 else 0 := by
      intro i
      by_cases hcond : a ≤ i ∧ i < b
      · have hi1 : i.1 + 1 < k := by have := b.2; omega
        let i' : Fin k := ⟨i.1 + 1, hi1⟩
        have hi_mem : i ∈ I := by rw [hI_eq, Finset.mem_Icc]; exact ⟨hcond.1, hcond.2.le⟩
        have hi'_mem : i' ∈ I := by
          rw [hI_eq, Finset.mem_Icc]
          exact ⟨Fin.le_def.mpr (by dsimp [i']; have := Fin.le_def.mp hcond.1; omega),
            Fin.le_def.mpr (by dsimp [i']; have := Fin.lt_def.mp hcond.2; omega)⟩
        simp only [hcond]
        rw [Finset.sum_eq_single i']
        · simp [i', hi_mem, hi'_mem]
        · intro j _ hne
          have hne_val : j.1 ≠ i.1 + 1 := fun h => hne (Fin.ext h)
          simp [hne_val]
        · intro h; exact absurd (Finset.mem_univ i') h
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso
          simp only [hI_eq, Finset.mem_Icc] at h
          have : a ≤ i ∧ i < b := ⟨h.2.1.1, Fin.lt_def.mpr (by
            have := Fin.le_def.mp h.2.2.2; omega)⟩
          exact hcond this
        · rfl
    simp_rw [hinner]
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun i : Fin k => a ≤ i ∧ i < b) = Finset.Ico a b := by
      ext i; simp [Finset.mem_Ico]
    rw [hfilt, Fin.card_Ico, hI_eq, Fin.card_Icc]
    have : a.1 ≤ b.1 := Fin.le_def.mp hab
    omega
  · have h0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    subst h0; simp

/-- Exact cut weight of `embedLayerCuts S` for any monotone chain `S` of `s`–`t` vertex cuts. -/
theorem cutWeight_layeredCap_of_monotone (isSum : Bool) {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] {s t : Fin n} {k : ℕ} {S : Fin k → Finset (Fin n)}
    (hs : ∀ i, s ∈ S i) (ht : ∀ i, t ∉ S i) (hmono : Monotone S) :
    cutWeight (layeredCap isSum G s t k) (embedLayerCuts S) =
      dmcM1 n k * (∑ i : Fin k, (G.outArcs (S i)).card) +
        if isSum then dSumHat (fun i => G.outArcs (S i))
        else dCovHat (fun i => G.outArcs (S i)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt s.2
  have hcw : cutWeight (layeredCap isSum G s t k) (embedLayerCuts S) =
      ∑ a : Fin (dmcN n k), ∑ b : Fin (dmcN n k),
        if a ∈ embedLayerCuts S ∧ b ∉ embedLayerCuts S then
          layeredCap isSum G s t k a b else 0 := by
    unfold cutWeight
    have h1 : ∀ a : Fin (dmcN n k),
        (∑ b ∈ Finset.univ \ embedLayerCuts S, layeredCap isSum G s t k a b) =
        ∑ b : Fin (dmcN n k), if b ∉ embedLayerCuts S then layeredCap isSum G s t k a b else 0 := by
      intro a
      rw [← Finset.sum_filter]
      congr 1; ext b; simp
    simp_rw [h1]
    have h2 : (∑ a ∈ embedLayerCuts S, ∑ b : Fin (dmcN n k),
          if b ∉ embedLayerCuts S then layeredCap isSum G s t k a b else 0) =
        ∑ a : Fin (dmcN n k), if a ∈ embedLayerCuts S then
          (∑ b : Fin (dmcN n k),
            if b ∉ embedLayerCuts S then layeredCap isSum G s t k a b else 0) else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext a; simp
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ embedLayerCuts S <;> simp [ha]
  rw [hcw, sum_fin_dmcN hn]
  have hrow_src : (∑ b : Fin (dmcN n k),
      if dmcSrc n k ∈ embedLayerCuts S ∧ b ∉ embedLayerCuts S then
        layeredCap isSum G s t k (dmcSrc n k) b else 0) = 0 := by
    rw [sum_fin_dmcN hn]
    have h0 : layeredCap isSum G s t k (dmcSrc n k) (dmcSrc n k) = 0 := by
      unfold layeredCap; simp [dmcSrc]
    have h1 : layeredCap isSum G s t k (dmcSrc n k) (dmcSnk n k) = 0 := by
      unfold layeredCap; simp [dmcSrc, dmcSnk]
    have h2 : ∀ (i : Fin k) (v : Fin n),
        (if dmcSrc n k ∈ embedLayerCuts S ∧ dmcLayerV i v ∉ embedLayerCuts S then
          layeredCap isSum G s t k (dmcSrc n k) (dmcLayerV i v) else 0) = 0 := by
      intro i v
      simp only [layeredCap_src_layerV, mem_embedLayerCuts_layerV]
      split_ifs with hvs hvs'
      · exfalso; exact hvs.2 (hvs' ▸ hs i)
      · rfl
      · rfl
    simp [h1, h2]
  have hrow_snk : (∑ b : Fin (dmcN n k),
      if dmcSnk n k ∈ embedLayerCuts S ∧ b ∉ embedLayerCuts S then
        layeredCap isSum G s t k (dmcSnk n k) b else 0) = 0 := by
    simp [notMem_embedLayerCuts_snk]
  rw [hrow_src, hrow_snk, zero_add, zero_add]
  have hrow_layer : ∀ (i : Fin k) (u : Fin n),
      (∑ b : Fin (dmcN n k),
        if dmcLayerV i u ∈ embedLayerCuts S ∧ b ∉ embedLayerCuts S then
          layeredCap isSum G s t k (dmcLayerV i u) b else 0) =
      ∑ j : Fin k, ∑ v : Fin n,
        if u ∈ S i ∧ v ∉ S j then
          (if G.Adj u v ∧ u ≠ v ∧ j.1 = i.1 then dmcM1 n k else 0) +
          (if G.Adj u v ∧ u ≠ v ∧ (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0)
        else 0 := by
    intro i u
    rw [sum_fin_dmcN hn]
    have hb_src : (if dmcLayerV i u ∈ embedLayerCuts S ∧ dmcSrc n k ∉ embedLayerCuts S then
        layeredCap isSum G s t k (dmcLayerV i u) (dmcSrc n k) else 0) = 0 := by
      simp [mem_embedLayerCuts_src]
    have hb_snk : (if dmcLayerV i u ∈ embedLayerCuts S ∧ dmcSnk n k ∉ embedLayerCuts S then
        layeredCap isSum G s t k (dmcLayerV i u) (dmcSnk n k) else 0) = 0 := by
      simp only [layeredCap_layerV_snk, mem_embedLayerCuts_layerV]
      split_ifs with h1 h2
      · exfalso; exact ht i (h2 ▸ h1.1)
      · rfl
      · rfl
    rw [hb_src, hb_snk, zero_add, zero_add]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [mem_embedLayerCuts_layerV, layeredCap_layerV_layerV]
    by_cases huv : u ∈ S i ∧ v ∉ S j
    · have hnot_m2 : ¬ (j.1 = i.1 + 1 ∧ u = v) := by
        rintro ⟨hj, rfl⟩
        have hle : i ≤ j := Fin.le_def.mpr (by omega)
        exact huv.2 (hmono hle huv.1)
      by_cases h1 : G.Adj u v ∧ u ≠ v ∧ j.1 = i.1
      · simp [huv, h1]
      · simp [huv, hnot_m2, h1]
    · simp [huv]
  simp_rw [hrow_layer]
  have hsplit_inner : ∀ (i : Fin k) (u : Fin n),
      (∑ j : Fin k, ∑ v : Fin n,
        if u ∈ S i ∧ v ∉ S j then
          (if G.Adj u v ∧ u ≠ v ∧ j.1 = i.1 then dmcM1 n k else 0) +
          (if G.Adj u v ∧ u ≠ v ∧ (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0)
        else 0) =
      (∑ v : Fin n, if u ∈ S i ∧ v ∉ S i ∧ G.Adj u v then dmcM1 n k else 0) +
      (∑ j : Fin k, ∑ v : Fin n,
        if u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧
            (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0) := by
    intro i u
    have hif : ∀ (j : Fin k) (v : Fin n),
        (if u ∈ S i ∧ v ∉ S j then
          (if G.Adj u v ∧ u ≠ v ∧ j.1 = i.1 then dmcM1 n k else 0) +
          (if G.Adj u v ∧ u ≠ v ∧ (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0)
        else 0) =
        (if u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧ j.1 = i.1 then dmcM1 n k else 0) +
        (if u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧
            (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0) := by
      intro j v
      by_cases huv : u ∈ S i ∧ v ∉ S j
      · simp only [huv, not_false_eq_true, true_and, ↓reduceIte]
      · have ha : ¬ (u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧ j.1 = i.1) :=
          fun h => huv ⟨h.1, h.2.1⟩
        have hb : ¬ (u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧
            (if isSum then i.1 < j.1 else j.1 = i.1 + 1)) := fun h => huv ⟨h.1, h.2.1⟩
        simp only [huv, ha, hb, ↓reduceIte]
    simp_rw [hif, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : u ∈ S i <;> by_cases hv : v ∉ S i <;> by_cases hadj : G.Adj u v
      · have hne : u ≠ v := fun h => hv (h ▸ hu)
        simp [hu, hv, hadj, hne]
      · simp [hu, hv, hadj]
      · simp [hu, hv, hadj]
      · simp [hu, hv, hadj]
      · simp [hu, hv, hadj]
      · simp [hu, hv, hadj]
      · simp [hu, hv, hadj]
      · simp [hu, hv, hadj]
    · intro j _ hne
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne_v : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
      simp [hne_v]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hsplit_inner, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcard : (G.outArcs (S i)).card =
        ∑ u : Fin n, ∑ v : Fin n, if u ∈ S i ∧ v ∉ S i ∧ G.Adj u v then 1 else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.card_filter]
      congr 1; ext ⟨u, v⟩; simp [Digraph.mem_outArcs]
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  · have hswap :
        (∑ i : Fin k, ∑ u : Fin n, ∑ j : Fin k, ∑ v : Fin n,
          if u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧
              (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0) =
        ∑ e : Fin n × Fin n, ∑ i : Fin k, ∑ j : Fin k,
          if (if isSum then i.1 < j.1 else j.1 = i.1 + 1) ∧
              e ∈ G.outArcs (S i) ∧ e ∈ G.outArcs (S j) then 1 else 0 := by
      calc (∑ i : Fin k, ∑ u : Fin n, ∑ j : Fin k, ∑ v : Fin n,
              if u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧
                  (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0)
          = ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin k, ∑ j : Fin k,
              if u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧
                  (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            calc ∑ i : Fin k, ∑ j : Fin k, ∑ v : Fin n, _
                = ∑ i : Fin k, ∑ v : Fin n, ∑ j : Fin k, _ :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ v : Fin n, ∑ i : Fin k, ∑ j : Fin k, _ := Finset.sum_comm
        _ = ∑ e : Fin n × Fin n, ∑ i : Fin k, ∑ j : Fin k,
              if e.1 ∈ S i ∧ e.2 ∉ S j ∧ G.Adj e.1 e.2 ∧ e.1 ≠ e.2 ∧
                  (if isSum then i.1 < j.1 else j.1 = i.1 + 1) then 1 else 0 := by
            rw [← Fintype.sum_prod_type']
        _ = _ := by
            refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => ?_
            have hcond : (u ∈ S i ∧ v ∉ S j ∧ G.Adj u v ∧ u ≠ v ∧
                (if isSum then i.1 < j.1 else j.1 = i.1 + 1)) ↔
                ((if isSum then i.1 < j.1 else j.1 = i.1 + 1) ∧
                  (u, v) ∈ G.outArcs (S i) ∧ (u, v) ∈ G.outArcs (S j)) := by
              simp only [Digraph.mem_outArcs]
              constructor
              · rintro ⟨hu, hv, hadj, hne, hord⟩
                have hij : i ≤ j := Fin.le_def.mpr (by cases isSum <;> simp at hord <;> omega)
                exact ⟨hord, ⟨hu, fun h => hv (hmono hij h), hadj⟩, ⟨hmono hij hu, hv, hadj⟩⟩
              · rintro ⟨hord, ⟨hu, hv', hadj⟩, ⟨hu', hv, _⟩⟩
                have hne : u ≠ v := fun h => hv' (h ▸ hu)
                exact ⟨hu, hv, hadj, hne, hord⟩
            simp only [hcond]
    rw [hswap]
    have hsub : edgeUnion (fun i => G.outArcs (S i)) ⊆ Finset.univ := Finset.subset_univ _
    cases isSum
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [dCovHat_eq_sum_superset hsub]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
      let I : Finset (Fin k) := Finset.univ.filter fun i => (u, v) ∈ G.outArcs (S i)
      have hcard : edgeMult (fun i => G.outArcs (S i)) (u, v) = I.card :=
        edgeMult_eq_card_filter _ _
      rw [hcard]
      have hterm : (∑ i : Fin k, ∑ j : Fin k,
          if j.1 = i.1 + 1 ∧ (u, v) ∈ G.outArcs (S i) ∧ (u, v) ∈ G.outArcs (S j) then 1 else 0) =
          ∑ i : Fin k, ∑ j : Fin k, if j.1 = i.1 + 1 ∧ i ∈ I ∧ j ∈ I then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [I]
      rw [hterm]
      exact sum_succ_indicator_interval I fun a b r ha hb har hrb => by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Digraph.mem_outArcs] at ha hb ⊢
        exact ⟨hmono har ha.1, fun hv => hb.2.1 (hmono hrb hv), ha.2.2⟩
    · simp only [↓reduceIte]
      rw [dSumHat_eq_sum_superset hsub]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
      let I : Finset (Fin k) := Finset.univ.filter fun i => (u, v) ∈ G.outArcs (S i)
      have hcard : edgeMult (fun i => G.outArcs (S i)) (u, v) = I.card :=
        edgeMult_eq_card_filter _ _
      rw [hcard]
      have hterm : (∑ i : Fin k, ∑ j : Fin k,
          if i.1 < j.1 ∧ (u, v) ∈ G.outArcs (S i) ∧ (u, v) ∈ G.outArcs (S j) then 1 else 0) =
          ∑ i : Fin k, ∑ j : Fin k, if i.1 < j.1 ∧ i ∈ I ∧ j ∈ I then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [I]
      rw [hterm]
      exact sum_lt_indicator_eq_choose_two I

/-- Any `s*`–`t*` cut `T` of `layeredCap` with weight `< dmcM2 n k` extracts a monotone chain of
`s`–`t` vertex cuts `S_0 ⊆ ⋯ ⊆ S_{k-1}`. -/
private theorem extractLayerCut_valid_of_lt_M2 (isSum : Bool) {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] {s t : Fin n} {k : ℕ} {T : Finset (Fin (dmcN n k))}
    (hsrc : dmcSrc n k ∈ T) (hsnk : dmcSnk n k ∉ T)
    (hlt : cutWeight (layeredCap isSum G s t k) T < dmcM2 n k) :
    (∀ i, s ∈ extractLayerCut T i) ∧ (∀ i, t ∉ extractLayerCut T i) ∧
      Monotone (extractLayerCut T) := by
  have hle_entry : ∀ a b : Fin (dmcN n k), a ∈ T → b ∉ T →
      layeredCap isSum G s t k a b ≤ cutWeight (layeredCap isSum G s t k) T := by
    intro a b ha hb
    unfold cutWeight
    have hb' : b ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb').trans
      (Finset.single_le_sum (f := fun u => ∑ v ∈ Finset.univ \ T, layeredCap isSum G s t k u v)
        (fun _ _ => Nat.zero_le _) ha)
  have hs_all : ∀ i : Fin k, s ∈ extractLayerCut T i := by
    intro i; simp only [extractLayerCut, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnot
    have hle := hle_entry (dmcSrc n k) (dmcLayerV i s) hsrc hnot
    simp only [layeredCap_src_layerV, ↓reduceIte] at hle
    omega
  have ht_all : ∀ i : Fin k, t ∉ extractLayerCut T i := by
    intro i; simp only [extractLayerCut, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hin
    have hle := hle_entry (dmcLayerV i t) (dmcSnk n k) hin hsnk
    simp only [layeredCap_layerV_snk, ↓reduceIte] at hle
    omega
  have hstep : ∀ (i j : Fin k), j.1 = i.1 + 1 → extractLayerCut T i ⊆ extractLayerCut T j := by
    intro i j hij v hv
    simp only [extractLayerCut, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    by_contra hnot
    have hle := hle_entry (dmcLayerV i v) (dmcLayerV j v) hv hnot
    simp only [layeredCap_layerV_layerV, hij, and_self, ↓reduceIte] at hle
    omega
  have hmono : ∀ i j : Fin k, i ≤ j → extractLayerCut T i ⊆ extractLayerCut T j := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
    induction d generalizing j with
    | zero =>
      have : i = j := Fin.ext (by omega)
      subst this; exact Finset.Subset.refl _
    | succ d ih =>
      let prev : Fin k := ⟨i.1 + d, by have := j.2; omega⟩
      have h1 : extractLayerCut T i ⊆ extractLayerCut T prev :=
        ih prev (Fin.le_def.mpr (by dsimp [prev]; omega)) rfl
      have h2 : extractLayerCut T prev ⊆ extractLayerCut T j :=
        hstep prev j (by dsimp [prev]; omega)
      exact h1.trans h2
  exact ⟨hs_all, ht_all, hmono⟩

/-- Upper bound on `dSumHat` and `dCovHat` of any `k`-tuple of edge subsets on `Fin n`. -/
private theorem dHat_le_k_sq_n_sq {n k : ℕ} (X : Fin k → Finset (Fin n × Fin n)) :
    dSumHat X ≤ k * k * n * n ∧ dCovHat X ≤ k * k * n * n := by
  have hmu_le : ∀ e, edgeMult X e ≤ k := fun e => by
    rw [edgeMult_eq_card_filter]
    exact (Finset.card_le_univ _).trans (by simp)
  have hchoose_le : ∀ e, (edgeMult X e).choose 2 ≤ k * k := fun e => by
    have h1 := hmu_le e
    have h2 : 2 * (edgeMult X e).choose 2 = edgeMult X e * (edgeMult X e - 1) := by
      have := Nat.choose_two_right (edgeMult X e)
      have hdiv : 2 ∣ edgeMult X e * (edgeMult X e - 1) := Nat.even_mul_pred_self _ |>.two_dvd
      omega
    have h3 : edgeMult X e * (edgeMult X e - 1) ≤ k * k :=
      Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans h1)
    omega
  constructor
  · rw [dSumHat_eq_sum_superset (Finset.subset_univ _)]
    calc ∑ e : Fin n × Fin n, (edgeMult X e).choose 2
        ≤ ∑ _e : Fin n × Fin n, k * k := Finset.sum_le_sum fun e _ => hchoose_le e
      _ = (n * n) * (k * k) := by simp
      _ = k * k * n * n := by ring
  · rw [dCovHat_eq_sum_superset (Finset.subset_univ _)]
    calc ∑ e : Fin n × Fin n, (edgeMult X e - 1)
        ≤ ∑ _e : Fin n × Fin n, k * k := Finset.sum_le_sum fun e _ => by
          have h1 : edgeMult X e - 1 ≤ k := (Nat.sub_le _ _).trans (hmu_le e)
          have h2 : k ≤ k * k := Nat.le_mul_self k
          omega
      _ = (n * n) * (k * k) := by simp
      _ = k * k * n * n := by ring

/-- **Optimality of minimum cuts in the layered flow network**: if `T` is any minimum `s*`–`t*`
cut of `layeredCap isSum G s t k` (`s ≠ t`), then `X_i := G.outArcs (extractLayerCut T i)` is a
left-right ordered `k`-tuple of minimum `s`–`t` cuts of `G` that globally minimizes `d̂_sum` (when
`isSum = true`) or `d̂_cov` (when `isSum = false`) and globally maximizes `d_sum` (resp. `d_cov`)
over ALL `k`-tuples `C : Fin k → MinCut G s t`, with exact cut weight
`dmcM1 n k * (k * minCutSize G s t) + d̂(X)`. -/
theorem layeredCap_minCut_optimal (isSum : Bool) {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] {s t : Fin n} (hst : s ≠ t) {k : ℕ}
    {T : Finset (Fin (dmcN n k))}
    (hmin : IsMinCutBetween (cutWeight (layeredCap isSum G s t k)) (dmcSrc n k) (dmcSnk n k) T) :
    let S := extractLayerCut T
    let X : Fin k → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
    (∀ i, IsMinSTCut G s t (X i)) ∧
    (∀ i j : Fin k, i ≤ j → CutLE G s t (X i) (X j)) ∧
    cutWeight (layeredCap isSum G s t k) T =
      dmcM1 n k * (k * minCutSize G s t) + (if isSum then dSumHat X else dCovHat X) ∧
    (∀ C : Fin k → MinCut G s t,
      if isSum then
        dSumHat X ≤ dSumHat (fun i => (C i).edges) ∧ dSum (fun i => (C i).edges) ≤ dSum X
      else
        dCovHat X ≤ dCovHat (fun i => (C i).edges) ∧ dCov (fun i => (C i).edges) ≤ dCov X) := by
  have hn : 0 < n := Nat.zero_lt_of_lt s.2
  obtain ⟨X₀, hX₀⟩ := exists_isMinSTCut G hst
  let S₀ : Fin k → Finset (Fin n) := fun _ => reachSet G X₀ s
  have hS₀_s : ∀ i, s ∈ S₀ i := fun _ => self_mem_reachSet G X₀ s
  have hS₀_t : ∀ i, t ∉ S₀ i := fun _ => not_mem_reachSet_of_isSTCut hX₀.isSTCut
  have hS₀_mono : Monotone S₀ := fun _ _ _ => Finset.Subset.refl _
  have hS₀_arcs : ∀ i, G.outArcs (S₀ i) = X₀ := fun _ => outArcs_reachSet_eq hX₀
  have hT₀_wt : cutWeight (layeredCap isSum G s t k) (embedLayerCuts S₀) =
      dmcM1 n k * (k * minCutSize G s t) +
        if isSum then dSumHat (fun _ : Fin k => X₀) else dCovHat (fun _ : Fin k => X₀) := by
    rw [cutWeight_layeredCap_of_monotone isSum G hS₀_s hS₀_t hS₀_mono]
    simp_rw [hS₀_arcs, hX₀.card_eq_minCutSize, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hlam_le : minCutSize G s t ≤ n * n := by
    rw [← hX₀.card_eq_minCutSize]
    exact (Finset.card_le_univ X₀).trans (by simp)
  have hT₀_lt_M2 : cutWeight (layeredCap isSum G s t k) (embedLayerCuts S₀) < dmcM2 n k := by
    rw [hT₀_wt]
    have hhat := dHat_le_k_sq_n_sq (fun _ : Fin k => X₀)
    have hmul : dmcM1 n k * (k * minCutSize G s t) ≤ k * n * n * dmcM1 n k := by
      have : k * minCutSize G s t ≤ k * (n * n) := Nat.mul_le_mul_left k hlam_le
      nlinarith
    unfold dmcM2
    cases isSum <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hT_le_T₀ : cutWeight (layeredCap isSum G s t k) T ≤
      cutWeight (layeredCap isSum G s t k) (embedLayerCuts S₀) :=
    hmin.le (mem_embedLayerCuts_src S₀) (notMem_embedLayerCuts_snk S₀)
  obtain ⟨hs_T, ht_T, hmono_T⟩ :=
    extractLayerCut_valid_of_lt_M2 isSum G hmin.left_mem hmin.right_notMem
      (hT_le_T₀.trans_lt hT₀_lt_M2)
  have hT_eq : T = embedLayerCuts (extractLayerCut T) :=
    eq_embedLayerCuts_extractLayerCut hmin.left_mem hmin.right_notMem hn
  set S := extractLayerCut T
  set X : Fin k → Finset (Fin n × Fin n) := fun i => G.outArcs (S i)
  have hT_wt : cutWeight (layeredCap isSum G s t k) T =
      dmcM1 n k * (∑ i : Fin k, (X i).card) + if isSum then dSumHat X else dCovHat X := by
    conv_lhs => rw [hT_eq]
    exact cutWeight_layeredCap_of_monotone isSum G hs_T ht_T hmono_T
  have hge_lam : ∀ i : Fin k, minCutSize G s t ≤ (X i).card :=
    fun i => minCutSize_le_card_outArcs (hs_T i) (ht_T i)
  have hsum_ge : k * minCutSize G s t ≤ ∑ i : Fin k, (X i).card := by
    calc k * minCutSize G s t = ∑ _i : Fin k, minCutSize G s t := by simp
      _ ≤ ∑ i : Fin k, (X i).card := Finset.sum_le_sum fun i _ => hge_lam i
  have hsum_eq : ∑ i : Fin k, (X i).card = k * minCutSize G s t := by
    by_contra hne
    have hgt : k * minCutSize G s t + 1 ≤ ∑ i : Fin k, (X i).card := by omega
    have hhat0 := dHat_le_k_sq_n_sq (fun _ : Fin k => X₀)
    have h1 : dmcM1 n k * (k * minCutSize G s t + 1) ≤
        cutWeight (layeredCap isSum G s t k) T := by
      rw [hT_wt]
      exact (Nat.mul_le_mul_left _ hgt).trans (Nat.le_add_right _ _)
    rw [hT₀_wt] at hT_le_T₀
    have hM1 : dmcM1 n k = k * k * n * n + 1 := rfl
    cases isSum <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT_le_T₀ <;> nlinarith
  have hcard_eq : ∀ i : Fin k, (X i).card = minCutSize G s t := by
    intro i
    by_contra hne
    have hgt : minCutSize G s t + 1 ≤ (X i).card := by have := hge_lam i; omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (X j).card) (Finset.mem_univ i)
    have hrest : ∑ j ∈ Finset.univ.erase i, minCutSize G s t ≤
        ∑ j ∈ Finset.univ.erase i, (X j).card :=
      Finset.sum_le_sum fun j _ => hge_lam j
    have hconst : ∑ _j ∈ Finset.univ.erase i, minCutSize G s t = (k - 1) * minCutSize G s t := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; exact Fin.elim0 i
    have hmul : minCutSize G s t + (k - 1) * minCutSize G s t = k * minCutSize G s t := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.succ_mul]; omega
    omega
  have hX_min : ∀ i : Fin k, IsMinSTCut G s t (X i) := fun i =>
    isMinSTCut_iff.mpr ⟨isSTCut_outArcs G (hs_T i) (ht_T i), fun Y hY => by
      rw [hcard_eq i]; exact minCutSize_le_card hY⟩
  have hX_ord : ∀ i j : Fin k, i ≤ j → CutLE G s t (X i) (X j) := by
    intro i j hij
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G hst
    have hSi_min : (unitNetwork G s t).IsMinCut (S i) :=
      isMinSTCut_outArcs_iff_isMinCut.mp ⟨hX_min i, hs_T i, ht_T i⟩
    have hSj_min : (unitNetwork G s t).IsMinCut (S j) :=
      isMinSTCut_outArcs_iff_isMinCut.mp ⟨hX_min j, hs_T j, ht_T j⟩
    let Xi : MinCut G s t := ⟨X i, hX_min i⟩
    let Xj : MinCut G s t := ⟨X j, hX_min j⟩
    change CutLE G s t Xi.edges Xj.edges
    rw [cutLE_iff_forall_cutPathIdx_le hP hdisj]
    intro pi
    obtain ⟨ri, hri, hpi, hei⟩ := minVertexCut_path_prefix hP hdisj hSi_min pi
    obtain ⟨rj, hrj, hpj, hej⟩ := minVertexCut_path_prefix hP hdisj hSj_min pi
    obtain ⟨_, _, hex_i⟩ := cutPathIdx_spec hP hdisj Xi pi
    obtain ⟨_, _, hex_j⟩ := cutPathIdx_spec hP hdisj Xj pi
    have hci : cutPathIdx hP hdisj Xi pi = ri := ((hex_i ri hri).mp ((hei ri hri).mpr rfl)).symm
    have hcj : cutPathIdx hP hdisj Xj pi = rj := ((hex_j rj hrj).mp ((hej rj hrj).mpr rfl)).symm
    rw [hci, hcj]
    have hri_lt : ri < (P pi).length := by rw [List.length_zip, List.length_tail] at hri; omega
    have hmem_Si : (P pi)[ri]'hri_lt ∈ S i := (hpi ri hri_lt).mpr le_rfl
    exact (hpj ri hri_lt).mp (hmono_T hij hmem_Si)
  rw [hsum_eq] at hT_wt
  refine ⟨hX_min, hX_ord, hT_wt, fun C => ?_⟩
  obtain ⟨C', hmult'⟩ := proposition_leftRightOrder C
  let SC' : Fin k → Finset (Fin n) := fun i => reachSet G (C'.cuts i).edges s
  have hSC'_s : ∀ i, s ∈ SC' i := fun i => self_mem_reachSet G (C'.cuts i).edges s
  have hSC'_t : ∀ i, t ∉ SC' i := fun i => not_mem_reachSet_of_isSTCut (C'.cuts i).isMin.isSTCut
  have hSC'_mono : Monotone SC' := fun i j hij =>
    minCut_le_iff_reachSet_subset.mp (C'.mono hij)
  have hSC'_arcs : ∀ i, G.outArcs (SC' i) = (C'.cuts i).edges := fun i =>
    outArcs_reachSet_eq (C'.cuts i).isMin
  have hTC'_wt : cutWeight (layeredCap isSum G s t k) (embedLayerCuts SC') =
      dmcM1 n k * (k * minCutSize G s t) +
        if isSum then dSumHat (fun i => (C'.cuts i).edges)
        else dCovHat (fun i => (C'.cuts i).edges) := by
    rw [cutWeight_layeredCap_of_monotone isSum G hSC'_s hSC'_t hSC'_mono]
    simp_rw [hSC'_arcs, fun i => (C'.cuts i).isMin.card_eq_minCutSize, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hT_le_TC' : cutWeight (layeredCap isSum G s t k) T ≤
      cutWeight (layeredCap isSum G s t k) (embedLayerCuts SC') :=
    hmin.le (mem_embedLayerCuts_src SC') (notMem_embedLayerCuts_snk SC')
  rw [hT_wt, hTC'_wt] at hT_le_TC'
  have hdsum_eq : dSumHat (fun i => (C'.cuts i).edges) = dSumHat (fun i => (C i).edges) := by
    rw [dSumHat_eq_sum_superset (Finset.subset_univ _),
      dSumHat_eq_sum_superset (Finset.subset_univ _)]
    exact Finset.sum_congr rfl fun e _ => by rw [hmult' e]
  have hdcov_eq : dCovHat (fun i => (C'.cuts i).edges) = dCovHat (fun i => (C i).edges) := by
    rw [dCovHat_eq_sum_superset (Finset.subset_univ _),
      dCovHat_eq_sum_superset (Finset.subset_univ _)]
    exact Finset.sum_congr rfl fun e _ => by rw [hmult' e]
  cases isSum
  · simp only [Bool.false_eq_true, ↓reduceIte] at hT_le_TC' ⊢
    have hhat : dCovHat X ≤ dCovHat (fun i => (C i).edges) := by omega
    refine ⟨hhat, ?_⟩
    have h1 := dCov_add_dCovHat (C := X) (lam := minCutSize G s t) hcard_eq
    have h2 := dCov_add_dCovHat (C := fun i => (C i).edges) (lam := minCutSize G s t)
      fun i => (C i).isMin.card_eq_minCutSize
    change dCov (fun i => (C i).edges) ≤ dCov X
    omega
  · simp only [↓reduceIte] at hT_le_TC' ⊢
    have hhat : dSumHat X ≤ dSumHat (fun i => (C i).edges) := by omega
    refine ⟨hhat, ?_⟩
    have h1 := dSum_add_two_mul_dSumHat (C := X) (lam := minCutSize G s t) hcard_eq
    have h2 := dSum_add_two_mul_dSumHat (C := fun i => (C i).edges) (lam := minCutSize G s t)
      fun i => (C i).isMin.card_eq_minCutSize
    change dSum (fun i => (C i).edges) ≤ dSum X
    omega


end Papers.arxiv_2303_07290
