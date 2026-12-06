module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2308_11146.CliqueMethods

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Principles Sparse Fast Matrix-Multiplication Clique Algorithms (`AYZ97` & `KKM00`)

This module proves from first principles, using verified `CslibFrontier` real matrix-multiplication
circuits (`ComputesMatMul ℝ`), the two sparse fast matrix-multiplication clique-counting algorithms
invoked in Section 4 (`main.tex:817–818, 845–847, 929–943`) of Chen, Dumitrescu, and Lingas,
*"Finding Small Complete Subgraphs Efficiently"* (`arXiv:2308.11146`).

## Main definitions

* `Papers.arxiv_2308_11146.kkmAfterNeighbors`: forward neighborhood ordering for the low-degree
  vertex pass in Kloks–Kratsch–Müller `K_4` counting.

## Main results

* `Papers.arxiv_2308_11146.exists_squareCircuit_of_omega_lt`: from `omega ℝ < τ`, obtains a
  uniform constant `c > 0` and exact `N × N` real matrix-multiplication circuits of size at most
  `c * N^τ` for every `N : ℕ`.
* `Papers.arxiv_2308_11146.ayz_triangle_count_complexity`: Alon–Yuster–Zwick `O(m^{2τ/(τ+1)})`
  exact triangle counting via heavy/light vertex partition + verified matrix-multiplication
  circuit (`main.tex:845–847, 943`).
* `Papers.arxiv_2308_11146.kkm_k4_count_complexity`: Kloks–Kratsch–Müller `O(m^{(τ+1)/2})`
  exact `K_4` counting via heavy/light vertex partition + verified matrix-multiplication circuits
  (`main.tex:818, 929–930`).
-/

namespace Papers.arxiv_2308_11146

open scoped Finset
open Cslib.Circuits Cslib.Circuits.Arithmetic.MatrixMultiplication

public section

/-- From `omega ℝ < τ`, obtain a uniform constant `c > 0` and exact `N × N` real matrix
multiplication circuits of size at most `c * N ^ τ` for every `N : ℕ` (including `N = 0`). -/
theorem exists_squareCircuit_of_omega_lt {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
      ∃ C : Circuit (arithSignature ℝ) (N * N + N * N) (N * N),
        ComputesMatMul ℝ C ∧ (C.size : ℝ) ≤ c * (N : ℝ) ^ τ := by
  have hne : {t : ℝ | AdmissibleExponent ℝ t}.Nonempty :=
    ⟨3, admissibleExponent_nine_quarters ℝ (by norm_num)⟩
  obtain ⟨t, ht_adm, ht_lt⟩ := exists_lt_of_csInf_lt hne hτ
  obtain ⟨c, hc_pos, hC⟩ := ht_adm (τ - t) (by linarith)
  refine ⟨c, hc_pos, fun N ↦ ?_⟩
  by_cases hN : N = 0
  · subst hN
    refine ⟨Circuit.wiring (arithSignature ℝ) Fin.elim0, fun _ _ ↦ ?_, ?_⟩
    · funext i; exact Fin.elim0 i
    · have hτ0 : 0 < τ := lt_of_le_of_lt (by norm_num) ((two_le_omega ℝ).trans_lt hτ)
      simp [Circuit.size_wiring, Real.zero_rpow hτ0.ne']
  · obtain ⟨C, hCm, hsz⟩ := hC N (Nat.pos_of_ne_zero hN)
    refine ⟨C, hCm, ?_⟩
    have hadd : t + (τ - t) = τ := by ring
    rwa [hadd] at hsz

private lemma card_cliqueFinset_induce_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (k : ℕ) :
    #((G.induce (H : Set V)).cliqueFinset k) =
      #((G.cliqueFinset k).filter fun T ↦ ∀ v ∈ T, v ∈ H) := by
  classical
  refine Finset.card_bij (fun S _ ↦ S.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro S hS
    have hS' := SimpleGraph.mem_cliqueFinset_iff.mp hS
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hS'.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h))
    · rw [Finset.card_map, hS'.2]
    · intro v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
      exact a.2
  · intro _ _ _ _ h
    exact Finset.map_injective (Function.Embedding.subtype _) h
  · intro T hT
    obtain ⟨hTclq, hTsub⟩ := Finset.mem_filter.mp hT
    have hT' := SimpleGraph.mem_cliqueFinset_iff.mp hTclq
    let S : Finset (H : Set V) := T.attach.image fun v ↦ ⟨v.1, hTsub v.1 v.2⟩
    have hSmap : S.map (Function.Embedding.subtype _) = T := by
      ext x
      simp only [S, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, _, ⟨y, hy, h⟩, hax⟩
        have hyx : y = x := (congrArg Subtype.val h).trans hax
        rwa [← hyx]
      · intro hx; exact ⟨x, hTsub x hx, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨S, SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, hSmap⟩
    · intro a ha b hb hab
      have haT : a.1 ∈ T := hSmap ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩
      have hbT : b.1 ∈ T := hSmap ▸ Finset.mem_map.mpr ⟨b, hb, rfl⟩
      exact hT'.1 haT hbT (fun h ↦ hab (Subtype.ext h))
    · rw [← Finset.card_map (Function.Embedding.subtype _), hSmap, hT'.2]

/-- Neighbors of `u` strictly following `u` under a vertex ordering `e : V ≃ Fin (Fintype.card V)`
or belonging to the high-degree set `H`. -/
def kkmAfterNeighbors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (e : V ≃ Fin (Fintype.card V)) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun w ↦ w ∈ H ∨ e u < e w

/-- Low-degree triangle scan step at `u ∈ Hᶜ`: filters `N(u)` to `N = kkmAfterNeighbors G H e u`
(charging `G.degree u` ticks) and tests all pairs `(v, w) ∈ N ×ˢ N` with `e v < e w` for
`G.Adj v w` (charging `N.card ^ 2` ticks). -/
def ayzLowDegStepM {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (e : V ≃ Fin (Fintype.card V)) (u : V) :
    Cslib.Algorithms.Lean.TimeM ℕ ℕ :=
  let N := kkmAfterNeighbors G H e u
  let pairs := (N ×ˢ N).filter fun p ↦ e p.1 < e p.2 ∧ G.Adj p.1 p.2
  ⟨pairs.card, G.degree u + N.card ^ 2⟩

/-- Full low-degree triangle-counting pass of Alon–Yuster–Zwick (`AYZ97`) over `Hᶜ` in
`TimeM ℕ ℕ`. -/
def ayzLowDegCountM {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (e : V ≃ Fin (Fintype.card V)) :
    Cslib.Algorithms.Lean.TimeM ℕ ℕ :=
  ⟨∑ u ∈ Hᶜ, (ayzLowDegStepM G H e u).ret, ∑ u ∈ Hᶜ, (ayzLowDegStepM G H e u).time⟩

/-- Exact correctness of `ayzLowDegCountM`: outputs the exact number of triangles in `G` having
at least one vertex in `Hᶜ`. -/
theorem ayzLowDegCountM_ret {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (e : V ≃ Fin (Fintype.card V)) :
    (ayzLowDegCountM G H e).ret = #((G.cliqueFinset 3).filter fun T ↦ ∃ u ∈ T, u ∉ H) := by
  classical
  change ∑ u ∈ Hᶜ, ((kkmAfterNeighbors G H e u ×ˢ kkmAfterNeighbors G H e u).filter
    fun p ↦ e p.1 < e p.2 ∧ G.Adj p.1 p.2).card = _
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2.1, p.2.2} : Finset V)) ?_ ?_ ?_
  · rintro ⟨u, v, w⟩ hp
    obtain ⟨hu, hp'⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hvw, hevw, hadj_vw⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hvN, hwN⟩ := Finset.mem_product.mp hvw
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_filter.mp hvN).1
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_filter.mp hwN).1
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      ⟨?_, ?_⟩, ⟨u, Finset.mem_insert_self _ _, Finset.mem_compl.mp hu⟩⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact huv
      · exact huw
      · exact huv.symm
      · exact (hxy rfl).elim
      · exact hadj_vw
      · exact huw.symm
      · exact hadj_vw.symm
      · exact (hxy rfl).elim
    · have h1 : u ∉ ({v, w} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huv.ne, huw.ne⟩
      have h2 : v ∉ ({w} : Finset V) := by simp [hadj_vw.ne]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  · rintro ⟨u₁, v₁, w₁⟩ hp₁ ⟨u₂, v₂, w₂⟩ hp₂ heq
    obtain ⟨hu₁, hp₁'⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨hu₂, hp₂'⟩ := Finset.mem_sigma.mp hp₂
    obtain ⟨hvw₁, hevw₁, _⟩ := Finset.mem_filter.mp hp₁'
    obtain ⟨hvw₂, hevw₂, _⟩ := Finset.mem_filter.mp hp₂'
    obtain ⟨hv₁N, hw₁N⟩ := Finset.mem_product.mp hvw₁
    obtain ⟨hv₂N, hw₂N⟩ := Finset.mem_product.mp hvw₂
    have hu₁H : u₁ ∉ H := Finset.mem_compl.mp hu₁
    have hu₂H : u₂ ∉ H := Finset.mem_compl.mp hu₂
    have hu12 : u₁ = u₂ := by
      by_contra hne
      have hu2_in : u₂ ∈ ({u₁, v₁, w₁} : Finset V) := heq ▸ Finset.mem_insert_self _ _
      have hu1_in : u₁ ∈ ({u₂, v₂, w₂} : Finset V) := heq.symm ▸ Finset.mem_insert_self _ _
      have hlt1 : e u₁ < e u₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in
        rcases hu2_in with h | rfl | rfl
        · exact (hne h.symm).elim
        · exact ((Finset.mem_filter.mp hv₁N).2).resolve_left hu₂H
        · exact ((Finset.mem_filter.mp hw₁N).2).resolve_left hu₂H
      have hlt2 : e u₂ < e u₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in
        rcases hu1_in with h | rfl | rfl
        · exact (hne h).elim
        · exact ((Finset.mem_filter.mp hv₂N).2).resolve_left hu₁H
        · exact ((Finset.mem_filter.mp hw₂N).2).resolve_left hu₁H
      exact lt_asymm hlt1 hlt2
    subst hu12
    have hmem : ∀ x, x ∈ ({v₁, w₁} : Finset V) ↔ x ∈ ({v₂, w₂} : Finset V) := fun x ↦ by
      have huv₁ : u₁ ≠ v₁ := ((G.mem_neighborFinset u₁ v₁).mp (Finset.mem_filter.mp hv₁N).1).ne
      have huw₁ : u₁ ≠ w₁ := ((G.mem_neighborFinset u₁ w₁).mp (Finset.mem_filter.mp hw₁N).1).ne
      have huv₂ : u₁ ≠ v₂ := ((G.mem_neighborFinset u₁ v₂).mp (Finset.mem_filter.mp hv₂N).1).ne
      have huw₂ : u₁ ≠ w₂ := ((G.mem_neighborFinset u₁ w₂).mp (Finset.mem_filter.mp hw₂N).1).ne
      by_cases hxu : x = u₁
      · subst hxu; simp [huv₁, huw₁, huv₂, huw₂]
      · have hx := Finset.ext_iff.mp (congrArg (fun S : Finset V ↦ S.erase u₁) heq) x
        simpa [Finset.mem_erase, hxu] using hx
    have hv1_mem := (hmem v₁).mp (by simp)
    have hw1_mem := (hmem w₁).mp (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_mem hw1_mem
    have hvw_eq : (v₁, w₁) = (v₂, w₂) := by
      rcases hv1_mem with rfl | rfl
      · rcases hw1_mem with h | rfl
        · exact (hevw₁.ne (congrArg e h.symm)).elim
        · rfl
      · rcases hw1_mem with rfl | h
        · exact (lt_asymm hevw₁ hevw₂).elim
        · exact (hevw₁.ne (congrArg e h.symm)).elim
    cases hvw_eq; rfl
  · intro T hT
    obtain ⟨hTclq, hlow⟩ := Finset.mem_filter.mp hT
    have hT' := SimpleGraph.mem_cliqueFinset_iff.mp hTclq
    let Tlow : Finset V := T.filter (· ∉ H)
    have hTlow_ne : Tlow.Nonempty := by
      obtain ⟨u, huT, huH⟩ := hlow
      exact ⟨u, Finset.mem_filter.mpr ⟨huT, huH⟩⟩
    let u : V := e.symm ((Tlow.image e).min' (hTlow_ne.image e))
    have hu_mem_low : u ∈ Tlow := by
      obtain ⟨w, hw, hwe⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (Tlow.image e) (hTlow_ne.image e))
      have : u = w := by simp [u, ← hwe]
      rwa [this]
    have huT : u ∈ T := (Finset.mem_filter.mp hu_mem_low).1
    have huH : u ∉ H := (Finset.mem_filter.mp hu_mem_low).2
    have hcard2 : (T.erase u).card = 2 := by rw [Finset.card_erase_of_mem huT, hT'.2]
    obtain ⟨a, b, hab, hTeq⟩ := Finset.card_eq_two.mp hcard2
    have hsub_after : ∀ x ∈ T.erase u, x ∈ kkmAfterNeighbors G H e u := fun x hx ↦ by
      obtain ⟨hxne, hxT⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u x).mpr (hT'.1 huT hxT hxne.symm), ?_⟩
      by_cases hxH : x ∈ H
      · exact Or.inl hxH
      · refine Or.inr (lt_of_le_of_ne ?_ (e.injective.ne hxne.symm))
        have hle := Finset.min'_le (Tlow.image e) (e x)
          (Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨hxT, hxH⟩))
        simpa [u] using hle
    have ha_mem : a ∈ T.erase u := hTeq ▸ by simp
    have hb_mem : b ∈ T.erase u := hTeq ▸ by simp
    have ha_adj : G.Adj a b :=
      hT'.1 (Finset.mem_of_mem_erase ha_mem) (Finset.mem_of_mem_erase hb_mem) hab
    rcases lt_or_gt_of_ne (e.injective.ne hab) with hlt | hgt
    · refine ⟨⟨u, (a, b)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_compl.mpr huH,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hsub_after a ha_mem, hsub_after b hb_mem⟩, hlt, ha_adj⟩⟩, ?_⟩
      rw [← Finset.insert_erase huT, hTeq]
    · refine ⟨⟨u, (b, a)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_compl.mpr huH,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hsub_after b hb_mem, hsub_after a ha_mem⟩, hgt, ha_adj.symm⟩⟩, ?_⟩
      rw [← Finset.insert_erase huT, hTeq, Finset.pair_comm]

/-- Time bound for `ayzLowDegCountM`: at most `2 * ∑ u ∈ Hᶜ, deg(u)^2` operations. -/
theorem ayzLowDegCountM_time_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (H : Finset V) (e : V ≃ Fin (Fintype.card V)) :
    (ayzLowDegCountM G H e).time ≤ 2 * ∑ u ∈ Hᶜ, G.degree u ^ 2 := by
  change ∑ u ∈ Hᶜ, (G.degree u + #(kkmAfterNeighbors G H e u) ^ 2) ≤ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hN : #(kkmAfterNeighbors G H e u) ≤ G.degree u :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (SimpleGraph.card_neighborFinset_eq_degree G u)
  have hdeg : G.degree u ≤ G.degree u ^ 2 := by
    rw [sq]; exact Nat.le_mul_self _
  have hsq : #(kkmAfterNeighbors G H e u) ^ 2 ≤ G.degree u ^ 2 :=
    Nat.pow_le_pow_left hN 2
  omega

/-- **Alon–Yuster–Zwick `O(m^{2τ/(τ+1)})` triangle counting (`main.tex:845–847, 943`)**:
for every `τ > omega ℝ`, there exists a uniform constant `C > 0` such that every finite simple
graph `G` with `m = #G.edgeFinset ≥ 1` admits a heavy/light vertex partition `H ∪ Hᶜ`, vertex
ordering `e`, and verified `#H × #H` matrix-multiplication circuit `circ` (`ComputesMatMul ℝ circ`)
such that `inH / 6 + (ayzLowDegCountM G H e).ret` equals `#(G.cliqueFinset 3)` with total
circuit + trace + `ayzLowDegCountM` work at most `C * m ^ (2 * τ / (τ + 1))`. -/
theorem ayz_triangle_count_complexity.{u} {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      ∃ (H : Finset V) (e : V ≃ Fin (Fintype.card V)) (eH : Fin #H ≃ (H : Set V))
        (circ : Circuit (arithSignature ℝ) (#H * #H + #H * #H) (#H * #H)),
        ComputesMatMul ℝ circ ∧
        let AH : Matrix (Fin #H) (Fin #H) ℝ := adjMatReal ((G.induce (H : Set V)).comap eH)
        let inH : ℝ := ∑ i : Fin #H, ∑ j : Fin #H,
          circ.eval (arithInterpretation ℝ) (matrixInputs ℝ AH AH)
            (finProdFinEquiv (i, j)) * AH j i
        (#(G.cliqueFinset 3) : ℝ) = inH / 6 + ((ayzLowDegCountM G H e).ret : ℝ) ∧
        ((circ.size + #H ^ 2 + (ayzLowDegCountM G H e).time : ℕ) : ℝ) ≤
          C * (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1)) := by
  classical
  have hτ2 : 2 < τ := (two_le_omega ℝ).trans_lt hτ
  obtain ⟨c₀, hc₀_pos, hcirc⟩ := exists_squareCircuit_of_omega_lt hτ
  refine ⟨(c₀ + 1) * (2 : ℝ) ^ τ + 8, by positivity, ?_⟩
  intro V _ _ G _ hm
  set mR : ℝ := (#G.edgeFinset : ℝ) with hmR_def
  have hm1 : (1 : ℝ) ≤ mR := by rw [hmR_def]; exact_mod_cast hm
  have hm0 : (0 : ℝ) < mR := lt_of_lt_of_le zero_lt_one hm1
  have hα_pos : 0 < (τ - 1) / (τ + 1) := div_pos (by linarith) (by linarith)
  have h1_le_pow : (1 : ℝ) ≤ mR ^ ((τ - 1) / (τ + 1)) :=
    Real.one_le_rpow hm1 hα_pos.le
  let Δ : ℕ := ⌈mR ^ ((τ - 1) / (τ + 1))⌉₊
  have hΔ_ge : mR ^ ((τ - 1) / (τ + 1)) ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (by positivity) hΔ_ge
  have hΔ_le : (Δ : ℝ) ≤ 2 * mR ^ ((τ - 1) / (τ + 1)) := by
    have hlt : (Δ : ℝ) < mR ^ ((τ - 1) / (τ + 1)) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let H : Finset V := Finset.univ.filter fun v ↦ Δ < G.degree v
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have eH : Fin #H ≃ (H : Set V) := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨circ, hCm, hsz⟩ := hcirc #H
  refine ⟨H, e, eH, circ, hCm, ?_, ?_⟩
  · -- Exact triangle count decomposition: `inH / 6 + (ayzLowDegCountM G H e).ret = #K_3`.
    rw [ayzLowDegCountM_ret, squareCircuit_triangle_count_spec (G.induce (H : Set V)) eH hCm]
    have hdiv : 6 * (#((G.induce (H : Set V)).cliqueFinset 3) : ℝ) / 6 =
        (#((G.induce (H : Set V)).cliqueFinset 3) : ℝ) := by ring
    rw [hdiv, card_cliqueFinset_induce_eq_filter]
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.cliqueFinset 3)
      (p := fun T ↦ ∀ v ∈ T, v ∈ H)
    have hnot : (G.cliqueFinset 3).filter (fun T ↦ ¬ ∀ v ∈ T, v ∈ H) =
        (G.cliqueFinset 3).filter (fun T ↦ ∃ u ∈ T, u ∉ H) := by
      ext T; simp
    rw [hnot] at hsplit
    exact_mod_cast hsplit.symm
  · -- Upper bound on `circ.size + #H^2 + (ayzLowDegCountM G H e).time`.
    have hsum_deg : ∑ v : V, G.degree v = 2 * #G.edgeFinset :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hH_mul : #H * Δ ≤ 2 * #G.edgeFinset := by
      calc #H * Δ = ∑ _v ∈ H, Δ := by simp
        _ ≤ ∑ v ∈ H, G.degree v := Finset.sum_le_sum fun v hv ↦
            (Finset.mem_filter.mp hv).2.le
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 2 * #G.edgeFinset := hsum_deg
    have hH_le : (#H : ℝ) ≤ 2 * mR ^ (2 / (τ + 1)) := by
      have hH_mulR : (#H : ℝ) * (Δ : ℝ) ≤ 2 * mR := by rw [hmR_def]; exact_mod_cast hH_mul
      have hdiv : (#H : ℝ) ≤ 2 * mR / (Δ : ℝ) := (le_div_iff₀ hΔ_pos).mpr hH_mulR
      have hdiv2 : 2 * mR / (Δ : ℝ) ≤ 2 * mR / mR ^ ((τ - 1) / (τ + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hΔ_ge
      have hpow : 2 * mR / mR ^ ((τ - 1) / (τ + 1)) = 2 * mR ^ (2 / (τ + 1)) := by
        rw [mul_div_assoc]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one mR]
        rw [← Real.rpow_sub hm0]
        congr 1
        field_simp [show (τ + 1 : ℝ) ≠ 0 by linarith]
        ring
      linarith
    have hH_part : ((circ.size + #H ^ 2 : ℕ) : ℝ) ≤
        (c₀ + 1) * (2 : ℝ) ^ τ * mR ^ (2 * τ / (τ + 1)) := by
      have hsq_le : ((#H : ℝ) ^ 2) ≤ (#H : ℝ) ^ τ := by
        by_cases hH0 : #H = 0
        · simp [hH0, Real.zero_rpow (show τ ≠ 0 by linarith)]
        · have hH1 : (1 : ℝ) ≤ (#H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH0
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num; linarith)
      have hpow_bound : (#H : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * mR ^ (2 * τ / (τ + 1)) := by
        calc (#H : ℝ) ^ τ
            ≤ (2 * mR ^ (2 / (τ + 1))) ^ τ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le (by linarith)
          _ = (2 : ℝ) ^ τ * (mR ^ (2 / (τ + 1))) ^ τ :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ τ * mR ^ (2 * τ / (τ + 1)) := by
              rw [← Real.rpow_mul hm0.le]
              congr 2; ring
      push_cast
      have h1 : (circ.size : ℝ) + (#H : ℝ) ^ 2 ≤ (c₀ + 1) * (#H : ℝ) ^ τ := by linarith
      calc (circ.size : ℝ) + (#H : ℝ) ^ 2
          ≤ (c₀ + 1) * (#H : ℝ) ^ τ := h1
        _ ≤ (c₀ + 1) * ((2 : ℝ) ^ τ * mR ^ (2 * τ / (τ + 1))) :=
            mul_le_mul_of_nonneg_left hpow_bound (by positivity)
        _ = (c₀ + 1) * (2 : ℝ) ^ τ * mR ^ (2 * τ / (τ + 1)) := by ring
    have hL_part : ((ayzLowDegCountM G H e).time : ℝ) ≤ 8 * mR ^ (2 * τ / (τ + 1)) := by
      have hnat : ∑ u ∈ Hᶜ, G.degree u ^ 2 ≤ Δ * (2 * #G.edgeFinset) := by
        calc ∑ u ∈ Hᶜ, G.degree u ^ 2
            ≤ ∑ u ∈ Hᶜ, Δ * G.degree u := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              have hle : G.degree u ≤ Δ := by
                have hnot : ¬ Δ < G.degree u := by
                  simpa [H] using Finset.mem_compl.mp hu
                omega
              rw [sq]
              exact Nat.mul_le_mul_right _ hle
          _ = Δ * ∑ u ∈ Hᶜ, G.degree u := by rw [← Finset.mul_sum]
          _ ≤ Δ * ∑ v : V, G.degree v :=
              Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
          _ = Δ * (2 * #G.edgeFinset) := by rw [hsum_deg]
      have htime_nat : (ayzLowDegCountM G H e).time ≤ 2 * (Δ * (2 * #G.edgeFinset)) :=
        (ayzLowDegCountM_time_le G H e).trans (Nat.mul_le_mul_left 2 hnat)
      have hR : ((ayzLowDegCountM G H e).time : ℝ) ≤ 2 * ((Δ : ℝ) * (2 * mR)) := by
        rw [hmR_def]; exact_mod_cast htime_nat
      calc ((ayzLowDegCountM G H e).time : ℝ)
          ≤ 2 * ((Δ : ℝ) * (2 * mR)) := hR
        _ ≤ 2 * ((2 * mR ^ ((τ - 1) / (τ + 1))) * (2 * mR)) := by
            gcongr
        _ = 8 * (mR ^ ((τ - 1) / (τ + 1)) * mR ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 8 * mR ^ (2 * τ / (τ + 1)) := by
            rw [← Real.rpow_add hm0]
            congr 2
            field_simp [show (τ + 1 : ℝ) ≠ 0 by linarith]
            ring
    have hcast : ((circ.size + #H ^ 2 + (ayzLowDegCountM G H e).time : ℕ) : ℝ) =
        ((circ.size + #H ^ 2 : ℕ) : ℝ) + ((ayzLowDegCountM G H e).time : ℝ) := by
      push_cast; ring
    rw [hcast]
    linarith

private lemma card_cliqueFinset_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (f : α ≃ β)
    (hadj : ∀ x y, G₁.Adj x y ↔ G₂.Adj (f x) (f y)) (k : ℕ) :
    #(G₁.cliqueFinset k) = #(G₂.cliqueFinset k) := by
  refine Finset.card_bij (fun (S : Finset α) _ ↦ S.image f) ?_ ?_ ?_
  · intro S hS
    have hS' := SimpleGraph.mem_cliqueFinset_iff.mp hS
    refine SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact (hadj a b).mp (hS'.1 ha hb (fun h ↦ hxy (h ▸ rfl)))
    · rw [Finset.card_image_of_injective _ f.injective, hS'.2]
  · intro _ _ _ _ h; exact Finset.image_injective f.injective h
  · intro T hT
    have hT' := SimpleGraph.mem_cliqueFinset_iff.mp hT
    refine ⟨T.image f.symm, SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact (hadj _ _).mpr (by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hT'.1 hx hy (fun h ↦ hab (h ▸ rfl)))
    · rw [Finset.card_image_of_injective _ f.symm.injective, hT'.2]
    · ext x; simp

private lemma sum_card_induce_high_eq_four_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    ∑ v ∈ H, #((G.induce ((H ∩ G.neighborFinset v : Finset V) : Set V)).cliqueFinset 3) =
      4 * #((G.induce (H : Set V)).cliqueFinset 4) := by
  classical
  let GH := G.induce (H : Set V)
  have hsum := sum_card_cliqueFinset_commonNeighbors GH 1 3
  have hch : (1 + 3).choose 1 = 4 := by decide
  rw [hch] at hsum
  rw [← hsum]
  refine Finset.sum_bij (fun v hv ↦ {⟨v, hv⟩}) ?_ ?_ ?_ ?_
  · intro v hv
    exact SimpleGraph.mem_cliqueFinset_iff.mpr
      ⟨by simp [SimpleGraph.IsClique], Finset.card_singleton _⟩
  · intro v₁ _ v₂ _ h
    exact congrArg Subtype.val (Finset.singleton_injective h)
  · intro C hC
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (SimpleGraph.mem_cliqueFinset_iff.mp hC).2
    exact ⟨v.1, v.2, hv.symm⟩
  · intro v hv
    let f : ((H ∩ G.neighborFinset v : Finset V) : Set V) ≃
        (commonNeighbors GH {⟨v, hv⟩} : Set (H : Set V)) :=
      { toFun := fun x ↦
          have hxH : x.1 ∈ H := (Finset.mem_inter.mp x.2).1
          have hxN : G.Adj v x.1 := (G.mem_neighborFinset v x.1).mp (Finset.mem_inter.mp x.2).2
          ⟨⟨x.1, hxH⟩, (mem_commonNeighbors GH {⟨v, hv⟩} ⟨x.1, hxH⟩).mpr ⟨
            fun hmem ↦ hxN.ne (congrArg Subtype.val (Finset.mem_singleton.mp hmem)).symm,
            fun u hu ↦ by
              have hu' : u = ⟨v, hv⟩ := Finset.mem_singleton.mp hu
              subst hu'; exact hxN⟩⟩
        invFun := fun z ↦
          have hzN : G.Adj v z.1.1 :=
            ((mem_commonNeighbors GH {⟨v, hv⟩} z.1).mp z.2).2 ⟨v, hv⟩ (Finset.mem_singleton_self _)
          ⟨z.1.1, Finset.mem_inter.mpr ⟨z.1.2, (G.mem_neighborFinset v z.1.1).mpr hzN⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    exact card_cliqueFinset_eq_of_equiv _ _ f (fun _ _ ↦ Iff.rfl) 3

private lemma sum_card_induce_low_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (e : V ≃ Fin (Fintype.card V)) :
    ∑ u ∈ Hᶜ, #((G.induce (kkmAfterNeighbors G H e u : Set V)).cliqueFinset 3) =
      #((G.cliqueFinset 4).filter fun C ↦ ∃ u ∈ C, u ∉ H) := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun p _ ↦ insert p.1 (p.2.map (Function.Embedding.subtype _))) ?_ ?_ ?_
  · intro ⟨u, T⟩ hp
    obtain ⟨hu, hT⟩ := Finset.mem_sigma.mp hp
    have huH : u ∉ H := Finset.mem_compl.mp hu
    have hT' := SimpleGraph.mem_cliqueFinset_iff.mp hT
    have hu_not : u ∉ T.map (Function.Embedding.subtype _) := by
      intro hm
      obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hm
      simp only [Function.Embedding.coe_subtype] at hw
      exact ((G.mem_neighborFinset u w.1).mp (Finset.mem_filter.mp w.2).1).ne hw.symm
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
      ⟨u, Finset.mem_insert_self _ _, huH⟩⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · exact (hxy rfl).elim
      · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hyT
        exact (G.mem_neighborFinset x w.1).mp (Finset.mem_filter.mp w.2).1
      · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hxT
        exact ((G.mem_neighborFinset y w.1).mp (Finset.mem_filter.mp w.2).1).symm
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxT
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hyT
        exact hT'.1 ha hb fun h ↦ hxy (congrArg Subtype.val h)
    · rw [Finset.card_insert_of_notMem hu_not, Finset.card_map, hT'.2]
  · intro ⟨u₁, T₁⟩ hp₁ ⟨u₂, T₂⟩ hp₂ heq
    obtain ⟨hu₁, _⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨hu₂, _⟩ := Finset.mem_sigma.mp hp₂
    have hu₁H : u₁ ∉ H := Finset.mem_compl.mp hu₁
    have hu₂H : u₂ ∉ H := Finset.mem_compl.mp hu₂
    have hu12 : u₁ = u₂ := by
      by_contra hne
      have hu2_in : u₂ ∈ insert u₁ (T₁.map (Function.Embedding.subtype _)) := by
        rw [heq]; exact Finset.mem_insert_self _ _
      have hu1_in : u₁ ∈ insert u₂ (T₂.map (Function.Embedding.subtype _)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hu2_in with h | h
      · exact hne h.symm
      · obtain ⟨w₂, _, hw₂⟩ := Finset.mem_map.mp h
        simp only [Function.Embedding.coe_subtype] at hw₂
        have hlt1 : e u₁ < e u₂ := by
          have hor := (Finset.mem_filter.mp w₂.2).2
          rw [hw₂] at hor
          exact hor.resolve_left hu₂H
        rcases Finset.mem_insert.mp hu1_in with h' | h'
        · exact hne h'
        · obtain ⟨w₁, _, hw₁⟩ := Finset.mem_map.mp h'
          simp only [Function.Embedding.coe_subtype] at hw₁
          have hlt2 : e u₂ < e u₁ := by
            have hor := (Finset.mem_filter.mp w₁.2).2
            rw [hw₁] at hor
            exact hor.resolve_left hu₁H
          exact lt_asymm hlt1 hlt2
    subst hu12
    have hmap : T₁.map (Function.Embedding.subtype _) = T₂.map (Function.Embedding.subtype _) := by
      have hnot₁ : u₁ ∉ T₁.map (Function.Embedding.subtype _) := by
        intro hm; obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hm
        simp only [Function.Embedding.coe_subtype] at hw
        exact ((G.mem_neighborFinset u₁ w.1).mp (Finset.mem_filter.mp w.2).1).ne hw.symm
      have hnot₂ : u₁ ∉ T₂.map (Function.Embedding.subtype _) := by
        intro hm; obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hm
        simp only [Function.Embedding.coe_subtype] at hw
        exact ((G.mem_neighborFinset u₁ w.1).mp (Finset.mem_filter.mp w.2).1).ne hw.symm
      have := congrArg (fun S : Finset V ↦ S.erase u₁) heq
      simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using this
    exact Sigma.ext rfl (heq_of_eq (Finset.map_injective (Function.Embedding.subtype _) hmap))
  · intro C hC
    obtain ⟨hCclq, hlow⟩ := Finset.mem_filter.mp hC
    have hC' := SimpleGraph.mem_cliqueFinset_iff.mp hCclq
    let Clow : Finset V := C.filter (· ∉ H)
    have hClow_ne : Clow.Nonempty := by
      obtain ⟨u, huC, huH⟩ := hlow
      exact ⟨u, Finset.mem_filter.mpr ⟨huC, huH⟩⟩
    let minIdx : Fin (Fintype.card V) := (Clow.image e).min' (hClow_ne.image e)
    let u : V := e.symm minIdx
    have hu_mem_low : u ∈ Clow := by
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (Finset.min'_mem (Clow.image e) (hClow_ne.image e))
      have : u = w := by simp [u, minIdx, ← hwe]
      rwa [this]
    have huC : u ∈ C := (Finset.mem_filter.mp hu_mem_low).1
    have huH : u ∉ H := (Finset.mem_filter.mp hu_mem_low).2
    have hsub_after : ∀ w ∈ C.erase u, w ∈ kkmAfterNeighbors G H e u := by
      intro w hw
      obtain ⟨hwne, hwC⟩ := Finset.mem_erase.mp hw
      refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr (hC'.1 huC hwC hwne.symm), ?_⟩
      by_cases hwH : w ∈ H
      · exact Or.inl hwH
      · refine Or.inr (lt_of_le_of_ne ?_ (e.injective.ne hwne.symm))
        have hle := Finset.min'_le (Clow.image e) (e w)
          (Finset.mem_image_of_mem e (Finset.mem_filter.mpr ⟨hwC, hwH⟩))
        simpa [u, minIdx] using hle
    let T : Finset (kkmAfterNeighbors G H e u : Set V) :=
      (C.erase u).attach.image fun w ↦ ⟨w.1, hsub_after w.1 w.2⟩
    have hTmap : T.map (Function.Embedding.subtype _) = C.erase u := by
      ext x
      simp only [T, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, _, ⟨y, hy, h⟩, hax⟩
        have hyx : y = x := (congrArg Subtype.val h).trans hax
        rwa [← hyx]
      · intro hx; exact ⟨x, hsub_after x hx, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨u, T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_compl.mpr huH,
      SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · intro a ha b hb hab
      have haC : a.1 ∈ C := Finset.mem_of_mem_erase (hTmap ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      have hbC : b.1 ∈ C := Finset.mem_of_mem_erase (hTmap ▸ Finset.mem_map.mpr ⟨b, hb, rfl⟩)
      exact hC'.1 haC hbC fun h ↦ hab (Subtype.ext h)
    · rw [← Finset.card_map (Function.Embedding.subtype _), hTmap,
        Finset.card_erase_of_mem huC, hC'.2]
    · rw [hTmap, Finset.insert_erase huC]

/-- **Kloks–Kratsch–Müller `O(m^{(τ+1)/2})` `K_4` counting (`main.tex:818, 929–930`)**:
for every `τ > omega ℝ`, there exists a uniform constant `C > 0` such that every finite simple
graph `G` with `m = #G.edgeFinset ≥ 1` admits a heavy/light vertex partition `H ∪ Hᶜ`, a vertex
ordering `e`, and families of verified matrix-multiplication circuits `circH v` (on `H ∩ N(v)` for
`v ∈ H`) and `circL u` (on `kkmAfterNeighbors G H e u` for `u ∈ Hᶜ`) recovering the exact `K_4`
count `#(G.cliqueFinset 4)` with total circuit + trace work at most `C * m ^ ((τ + 1) / 2)`. -/
theorem kkm_k4_count_complexity.{u} {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      ∃ (H : Finset V) (e : V ≃ Fin (Fintype.card V))
        (eH : ∀ v : H, Fin #(H ∩ G.neighborFinset v.1) ≃
          ((H ∩ G.neighborFinset v.1 : Finset V) : Set V))
        (circH : ∀ v : H, Circuit (arithSignature ℝ)
          (#(H ∩ G.neighborFinset v.1) * #(H ∩ G.neighborFinset v.1) +
           #(H ∩ G.neighborFinset v.1) * #(H ∩ G.neighborFinset v.1))
          (#(H ∩ G.neighborFinset v.1) * #(H ∩ G.neighborFinset v.1)))
        (eL : ∀ u : (Hᶜ : Finset V), Fin #(kkmAfterNeighbors G H e u.1) ≃
          ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V))
        (circL : ∀ u : (Hᶜ : Finset V), Circuit (arithSignature ℝ)
          (#(kkmAfterNeighbors G H e u.1) * #(kkmAfterNeighbors G H e u.1) +
           #(kkmAfterNeighbors G H e u.1) * #(kkmAfterNeighbors G H e u.1))
          (#(kkmAfterNeighbors G H e u.1) * #(kkmAfterNeighbors G H e u.1))),
        (∀ v, ComputesMatMul ℝ (circH v)) ∧
        (∀ u, ComputesMatMul ℝ (circL u)) ∧
        let inH : H → ℝ := fun v ↦
          let Av := adjMatReal ((G.induce ((H ∩ G.neighborFinset v.1 : Finset V) : Set V)).comap
            (eH v))
          ∑ i, ∑ j, (circH v).eval (arithInterpretation ℝ) (matrixInputs ℝ Av Av)
            (finProdFinEquiv (i, j)) * Av j i
        let inL : (Hᶜ : Finset V) → ℝ := fun u ↦
          let Au := adjMatReal ((G.induce ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V)).comap
            (eL u))
          ∑ i, ∑ j, (circL u).eval (arithInterpretation ℝ) (matrixInputs ℝ Au Au)
            (finProdFinEquiv (i, j)) * Au j i
        (#(G.cliqueFinset 4) : ℝ) =
          (∑ v : H, inH v / 6) / 4 + ∑ u : (Hᶜ : Finset V), inL u / 6 ∧
        ((∑ v : H, ((circH v).size + #(H ∩ G.neighborFinset v.1) ^ 2) +
          ∑ u : (Hᶜ : Finset V), ((circL u).size + #(kkmAfterNeighbors G H e u.1) ^ 2) : ℕ) : ℝ) ≤
          C * (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2) := by
  classical
  have hτ2 : 2 < τ := (two_le_omega ℝ).trans_lt hτ
  obtain ⟨c₀, hc₀_pos, hcirc⟩ := exists_squareCircuit_of_omega_lt hτ
  refine ⟨(c₀ + 1) * ((2 : ℝ) ^ (τ + 1) + (2 : ℝ) ^ τ), by positivity, ?_⟩
  intro V _ _ G _ hm
  set mR : ℝ := (#G.edgeFinset : ℝ) with hmR_def
  have hm1 : (1 : ℝ) ≤ mR := by rw [hmR_def]; exact_mod_cast hm
  have hm0 : (0 : ℝ) < mR := lt_of_lt_of_le zero_lt_one hm1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt mR := Real.one_le_sqrt.mpr hm1
  let Δ : ℕ := ⌈Real.sqrt mR⌉₊
  have hΔ_ge : Real.sqrt mR ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (by positivity) hΔ_ge
  have hΔ_le : (Δ : ℝ) ≤ 2 * Real.sqrt mR := by
    have hlt : (Δ : ℝ) < Real.sqrt mR + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let H : Finset V := Finset.univ.filter fun v ↦ Δ < G.degree v
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eH : ∀ v : H, Fin #(H ∩ G.neighborFinset v.1) ≃
      ((H ∩ G.neighborFinset v.1 : Finset V) : Set V) :=
    fun v ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let eL : ∀ u : (Hᶜ : Finset V), Fin #(kkmAfterNeighbors G H e u.1) ≃
      ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V) :=
    fun u ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  choose circH hCmH hszH using fun v : H ↦ hcirc #(H ∩ G.neighborFinset v.1)
  choose circL hCmL hszL using fun u : (Hᶜ : Finset V) ↦ hcirc #(kkmAfterNeighbors G H e u.1)
  refine ⟨H, e, eH, circH, eL, circL, hCmH, hCmL, ?_, ?_⟩
  · -- Exact `K_4` count decomposition.
    have hHsum : ∑ v : H, (∑ i, ∑ j,
        (circH v).eval (arithInterpretation ℝ)
          (matrixInputs ℝ
            (adjMatReal ((G.induce
              ((H ∩ G.neighborFinset v.1 : Finset V) : Set V)).comap (eH v)))
            (adjMatReal ((G.induce
              ((H ∩ G.neighborFinset v.1 : Finset V) : Set V)).comap (eH v))))
          (finProdFinEquiv (i, j)) *
          adjMatReal ((G.induce
            ((H ∩ G.neighborFinset v.1 : Finset V) : Set V)).comap (eH v)) j i) /
        6 = 4 * (#((G.induce (H : Set V)).cliqueFinset 4) : ℝ) := by
      have hterm : ∀ v : H, (∑ i, ∑ j,
          (circH v).eval (arithInterpretation ℝ)
            (matrixInputs ℝ
              (adjMatReal ((G.induce
                ((H ∩ G.neighborFinset v.1 : Finset V) : Set V)).comap (eH v)))
              (adjMatReal ((G.induce
                ((H ∩ G.neighborFinset v.1 : Finset V) : Set V)).comap (eH v))))
            (finProdFinEquiv (i, j)) *
            adjMatReal ((G.induce
              ((H ∩ G.neighborFinset v.1 : Finset V) : Set V)).comap (eH v)) j i) / 6 =
          (#((G.induce
            ((H ∩ G.neighborFinset v.1 : Finset V) : Set V)).cliqueFinset 3) : ℝ) := by
        intro v
        rw [squareCircuit_triangle_count_spec _ (eH v) (hCmH v)]
        ring
      simp_rw [hterm]
      rw [Finset.sum_coe_sort H (fun v ↦
        (#((G.induce ((H ∩ G.neighborFinset v : Finset V) : Set V)).cliqueFinset 3) : ℝ))]
      exact_mod_cast sum_card_induce_high_eq_four_mul G H
    have hLsum : ∑ u : (Hᶜ : Finset V), (∑ i, ∑ j,
        (circL u).eval (arithInterpretation ℝ)
          (matrixInputs ℝ
            (adjMatReal ((G.induce ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V)).comap
              (eL u)))
            (adjMatReal ((G.induce ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V)).comap
              (eL u))))
          (finProdFinEquiv (i, j)) *
          adjMatReal ((G.induce ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V)).comap (eL u))
            j i) / 6 =
        (#((G.cliqueFinset 4).filter fun C ↦ ∃ u ∈ C, u ∉ H) : ℝ) := by
      have hterm : ∀ u : (Hᶜ : Finset V), (∑ i, ∑ j,
          (circL u).eval (arithInterpretation ℝ)
            (matrixInputs ℝ
              (adjMatReal ((G.induce ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V)).comap
                (eL u)))
              (adjMatReal ((G.induce ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V)).comap
                (eL u))))
            (finProdFinEquiv (i, j)) *
            adjMatReal ((G.induce ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V)).comap (eL u))
              j i) / 6 =
          (#((G.induce
            ((kkmAfterNeighbors G H e u.1 : Finset V) : Set V)).cliqueFinset 3) : ℝ) := by
        intro u
        rw [squareCircuit_triangle_count_spec _ (eL u) (hCmL u)]
        ring
      simp_rw [hterm]
      rw [Finset.sum_coe_sort (Hᶜ) (fun u ↦
        (#((G.induce ((kkmAfterNeighbors G H e u : Finset V) : Set V)).cliqueFinset 3) : ℝ))]
      exact_mod_cast sum_card_induce_low_eq_filter G H e
    rw [hHsum, hLsum]
    have hdiv4 : 4 * (#((G.induce (H : Set V)).cliqueFinset 4) : ℝ) / 4 =
        (#((G.induce (H : Set V)).cliqueFinset 4) : ℝ) := by ring
    rw [hdiv4, card_cliqueFinset_induce_eq_filter]
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.cliqueFinset 4)
      (p := fun C ↦ ∀ v ∈ C, v ∈ H)
    have hnot : (G.cliqueFinset 4).filter (fun C ↦ ¬ ∀ v ∈ C, v ∈ H) =
        (G.cliqueFinset 4).filter (fun C ↦ ∃ u ∈ C, u ∉ H) := by
      ext C; simp
    rw [hnot] at hsplit
    exact_mod_cast hsplit.symm
  · -- Total circuit + trace work bound: `O(m^{(τ + 1) / 2})`.
    have hsum_deg : ∑ v : V, G.degree v = 2 * #G.edgeFinset :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hH_mul : #H * Δ ≤ 2 * #G.edgeFinset := by
      calc #H * Δ = ∑ _v ∈ H, Δ := by simp
        _ ≤ ∑ v ∈ H, G.degree v := Finset.sum_le_sum fun v hv ↦
            (Finset.mem_filter.mp hv).2.le
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 2 * #G.edgeFinset := hsum_deg
    have hH_le : (#H : ℝ) ≤ 2 * mR ^ (1 / 2 : ℝ) := by
      have hH_mulR : (#H : ℝ) * (Δ : ℝ) ≤ 2 * mR := by rw [hmR_def]; exact_mod_cast hH_mul
      have hdiv : (#H : ℝ) ≤ 2 * mR / Real.sqrt mR :=
        ((le_div_iff₀ hΔ_pos).mpr hH_mulR).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hΔ_ge)
      have hsimp : 2 * mR / Real.sqrt mR = 2 * mR ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one mR]
        rw [← Real.rpow_sub hm0]
        congr 1; norm_num
      linarith
    have hsq_rpow : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ (n : ℝ) ^ τ := fun n ↦ by
      by_cases hn : n = 0
      · simp [hn, Real.zero_rpow (show τ ≠ 0 by linarith)]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
    have hH_work : ((∑ v : H, ((circH v).size + #(H ∩ G.neighborFinset v.1) ^ 2) : ℕ) : ℝ) ≤
        (c₀ + 1) * (2 : ℝ) ^ (τ + 1) * mR ^ ((τ + 1) / 2) := by
      push_cast
      calc ∑ v : H, (((circH v).size : ℝ) + (#(H ∩ G.neighborFinset v.1) : ℝ) ^ 2)
          ≤ ∑ _v : H, (c₀ + 1) * (#H : ℝ) ^ τ := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hle : (#(H ∩ G.neighborFinset v.1) : ℝ) ≤ (#H : ℝ) := by
              exact_mod_cast Finset.card_le_card Finset.inter_subset_left
            have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by linarith : (0 : ℝ) ≤ τ)
            have h1 := hszH v
            have h2 := hsq_rpow #(H ∩ G.neighborFinset v.1)
            nlinarith
        _ = (#H : ℝ) * ((c₀ + 1) * (#H : ℝ) ^ τ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ = (c₀ + 1) * (#H : ℝ) ^ (τ + 1) := by
            by_cases hH0 : #H = 0
            · simp [hH0, Real.zero_rpow (show τ + 1 ≠ 0 by linarith)]
            · have hHp : (0 : ℝ) < (#H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH0
              rw [Real.rpow_add_one hHp.ne']; ring
        _ ≤ (c₀ + 1) * (2 * mR ^ (1 / 2 : ℝ)) ^ (τ + 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le (by linarith)) (by positivity)
        _ = (c₀ + 1) * (2 : ℝ) ^ (τ + 1) * mR ^ ((τ + 1) / 2) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hm0.le]
            have hexp : (1 / 2 : ℝ) * (τ + 1) = (τ + 1) / 2 := by ring
            rw [hexp]; ring
    have hL_work : ((∑ u : (Hᶜ : Finset V),
        ((circL u).size + #(kkmAfterNeighbors G H e u.1) ^ 2) : ℕ) : ℝ) ≤
        (c₀ + 1) * (2 : ℝ) ^ τ * mR ^ ((τ + 1) / 2) := by
      push_cast
      have hdeg_le : ∀ u : (Hᶜ : Finset V), (G.degree u.1 : ℝ) ≤ (Δ : ℝ) := fun u ↦ by
        have hnot : ¬ Δ < G.degree u.1 := by simpa [H] using Finset.mem_compl.mp u.2
        exact_mod_cast Nat.le_of_not_lt hnot
      calc ∑ u : (Hᶜ : Finset V),
            (((circL u).size : ℝ) + (#(kkmAfterNeighbors G H e u.1) : ℝ) ^ 2)
          ≤ ∑ u : (Hᶜ : Finset V), (c₀ + 1) * ((Δ : ℝ) ^ (τ - 1) * (G.degree u.1 : ℝ)) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have hle_deg : (#(kkmAfterNeighbors G H e u.1) : ℝ) ≤ (G.degree u.1 : ℝ) := by
              have hsub : kkmAfterNeighbors G H e u.1 ⊆ G.neighborFinset u.1 :=
                Finset.filter_subset _ _
              exact_mod_cast (Finset.card_le_card hsub).trans_eq
                (SimpleGraph.card_neighborFinset_eq_degree G u.1)
            have hpow1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hle_deg (by linarith : (0 : ℝ) ≤ τ)
            have hpow2 : (G.degree u.1 : ℝ) ^ τ ≤ (Δ : ℝ) ^ (τ - 1) * (G.degree u.1 : ℝ) := by
              by_cases hd0 : G.degree u.1 = 0
              · simp [hd0, Real.zero_rpow (show τ ≠ 0 by linarith)]
              · have hdp : (0 : ℝ) < (G.degree u.1 : ℝ) := by
                  exact_mod_cast Nat.pos_of_ne_zero hd0
                have hsplit : (G.degree u.1 : ℝ) ^ τ =
                    (G.degree u.1 : ℝ) ^ (τ - 1) * (G.degree u.1 : ℝ) := by
                  rw [← Real.rpow_add_one hdp.ne']
                  congr 1; ring
                rw [hsplit]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) (hdeg_le u) (by linarith)) hdp.le
            have h1 := hszL u
            have h2 := hsq_rpow #(kkmAfterNeighbors G H e u.1)
            nlinarith
        _ = (c₀ + 1) * (Δ : ℝ) ^ (τ - 1) * ∑ u : (Hᶜ : Finset V), (G.degree u.1 : ℝ) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
        _ ≤ (c₀ + 1) * (2 * mR ^ (1 / 2 : ℝ)) ^ (τ - 1) * (2 * mR) := by
            have hΔ_rpow : (Δ : ℝ) ^ (τ - 1) ≤ (2 * mR ^ (1 / 2 : ℝ)) ^ (τ - 1) := by
              rw [← Real.sqrt_eq_rpow]
              exact Real.rpow_le_rpow hΔ_pos.le hΔ_le (by linarith)
            have hsum_le : ∑ u : (Hᶜ : Finset V), (G.degree u.1 : ℝ) ≤ 2 * mR := by
              rw [Finset.sum_coe_sort (Hᶜ) (fun u ↦ (G.degree u : ℝ)), hmR_def]
              have hnat : ∑ u ∈ Hᶜ, G.degree u ≤ 2 * #G.edgeFinset := by
                rw [← hsum_deg]
                exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              exact_mod_cast hnat
            exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ_rpow (by positivity)) hsum_le
              (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
        _ = (c₀ + 1) * (2 : ℝ) ^ τ * mR ^ ((τ + 1) / 2) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hm0.le]
            have h2pow : (2 : ℝ) ^ (τ - 1) * 2 = (2 : ℝ) ^ τ := by
              rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
            have hmpow : mR ^ ((1 / 2 : ℝ) * (τ - 1)) * mR = mR ^ ((τ + 1) / 2) := by
              rw [← Real.rpow_add_one hm0.ne']
              congr 1; ring
            calc (c₀ + 1) * ((2 : ℝ) ^ (τ - 1) * mR ^ ((1 / 2 : ℝ) * (τ - 1))) * (2 * mR)
                = (c₀ + 1) * ((2 : ℝ) ^ (τ - 1) * 2) * (mR ^ ((1 / 2 : ℝ) * (τ - 1)) * mR) := by
                  ring
              _ = (c₀ + 1) * (2 : ℝ) ^ τ * mR ^ ((τ + 1) / 2) := by rw [h2pow, hmpow]
    have hcast :
        ((∑ v : H, ((circH v).size + #(H ∩ G.neighborFinset v.1) ^ 2) +
          ∑ u : (Hᶜ : Finset V),
            ((circL u).size + #(kkmAfterNeighbors G H e u.1) ^ 2) : ℕ) : ℝ) =
        ((∑ v : H, ((circH v).size + #(H ∩ G.neighborFinset v.1) ^ 2) : ℕ) : ℝ) +
        ((∑ u : (Hᶜ : Finset V),
            ((circL u).size + #(kkmAfterNeighbors G H e u.1) ^ 2) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    linarith

end

end Papers.arxiv_2308_11146
