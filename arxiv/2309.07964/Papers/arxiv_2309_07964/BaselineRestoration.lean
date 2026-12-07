module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v2),
   https://arxiv.org/abs/2309.07964v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.WalkPartitions

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Baseline Restoration Lemmas (`arXiv:2309.07964v2`, Section 1)

The Original Restoration Lemma of Afek et al. and its additive fault-tolerance tradeoff
corollary, derived via potential functions, linear dependencies of shortcut fault vectors, and
Hall's theorem.

## Main declarations

- `Papers.arxiv_2309_07964.baseline_restoration`: every `f`-fault replacement path partitions
  into `f + 1` shortest paths in the pre-failure graph.
- `Papers.arxiv_2309_07964.isRestorableNat_add_one_zero` and
  `Papers.arxiv_2309_07964.isRestorable_add_one_zero`: `(f + 1, 0)` is restorable relative
  to `f` edge faults in every universe `u`.
- `Papers.arxiv_2309_07964.additive_restoration_tradeoff`: for `k ≤ f`, every `f`-fault
  replacement path partitions into at most `k + 1` `(f - k)`-fault replacement paths.
- `Papers.arxiv_2309_07964.isRestorableNat_additive_tradeoff` and
  `Papers.arxiv_2309_07964.isRestorable_additive_tradeoff`: `(k + 1, f - k)` is restorable
  relative to `f` edge faults whenever `k ≤ f`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.07964v2`, Section 1):
- Section 1 `\label{thm:baserestoration}`: `baseline_restoration`,
  `isRestorableNat_add_one_zero`, `isRestorable_add_one_zero`.
- Section 1 `\label{cor:baserestoration}`: `additive_restoration_tradeoff`,
  `isRestorableNat_additive_tradeoff`, `isRestorable_additive_tradeoff`.

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section BaselineRestoration

private lemma isSubwalk_copy {V : Type*} {G : SimpleGraph V} {s t u v u' v' : V}
    {p : G.Walk s t} {q : G.Walk u v} (hu : u = u') (hv : v = v')
    (hq : q.IsSubwalk p) : (q.copy hu hv).IsSubwalk p := by
  subst hu hv
  exact hq

private lemma exists_longest_shortest_slice {V : Type*} (G : SimpleGraph V)
    {s t : V} (p : G.Walk s t) (a : ℕ) (ha : a < p.length) :
    ∃ b : ℕ, a < b ∧ b ≤ p.length ∧
      IsShortestWalk G (walkSlice p a b) ∧
      (b < p.length → ¬ IsShortestWalk G (walkSlice p a (b + 1))) := by
  have hmax : ∃ b, a < b ∧ b ≤ p.length ∧ IsShortestWalk G (walkSlice p a b) := by
    refine ⟨a + 1, Nat.lt_succ_self a, ha, ?_⟩
    rw [isShortestWalk_iff, length_walkSlice p (Nat.le_succ a) ha]
    have hadj : G.Adj (p.getVert a) (p.getVert (a + (a + 1 - a))) := by
      convert p.adj_getVert_succ ha using 2
      omega
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    omega
  classical
  let S : Finset ℕ := (Finset.Icc (a + 1) p.length).filter
    fun b ↦ IsShortestWalk G (walkSlice p a b)
  obtain ⟨b0, hb0_mem⟩ := hmax
  have hS_ne : S.Nonempty :=
    ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb0_mem.1, hb0_mem.2.1⟩, hb0_mem.2.2⟩⟩
  let b := S.max' hS_ne
  have hb_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  obtain ⟨ha_lt, hb_le⟩ := Finset.mem_Icc.mp hb_mem.1
  refine ⟨b, ha_lt, hb_le, hb_mem.2, fun hlt hshort ↦ ?_⟩
  have hle := S.le_max' (b + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlt⟩, hshort⟩)
  omega

private noncomputable def greedyShortestChain {V : Type*} (G : SimpleGraph V)
    {s t : V} (p : G.Walk s t) :
    Σ' (m : ℕ) (c : ℕ → ℕ),
      c 0 = 0 ∧ c m = p.length ∧
      (∀ i < m, c i < c (i + 1)) ∧
      (∀ i < m, IsShortestWalk G (walkSlice p (c i) (c (i + 1)))) ∧
      (∀ i, i + 1 < m → ¬ IsShortestWalk G (walkSlice p (c i) (c (i + 1) + 1))) :=
  if h0 : p.length = 0 then
    ⟨0, fun _ ↦ 0, rfl, h0.symm, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  else
    let rec go : ∀ (fuel a : ℕ), a ≤ p.length → p.length - a ≤ fuel →
        Σ' (k : ℕ) (c : ℕ → ℕ),
          c 0 = a ∧ c k = p.length ∧
          (∀ i < k, c i < c (i + 1)) ∧
          (∀ i < k, IsShortestWalk G (walkSlice p (c i) (c (i + 1)))) ∧
          (∀ i, i + 1 < k → ¬ IsShortestWalk G (walkSlice p (c i) (c (i + 1) + 1)))
      | 0, a, ha, hfuel =>
        have ha_eq : a = p.length := by omega
        ⟨0, fun _ ↦ p.length, ha_eq.symm, rfl, fun _ h ↦ by omega, fun _ h ↦ by omega,
          fun _ h ↦ by omega⟩
      | fuel + 1, a, ha, hfuel =>
        if ha_eq : a = p.length then
          ⟨0, fun _ ↦ p.length, ha_eq.symm, rfl, fun _ h ↦ by omega, fun _ h ↦ by omega,
            fun _ h ↦ by omega⟩
        else
          let hstep := exists_longest_shortest_slice G p a (lt_of_le_of_ne ha ha_eq)
          let b := Classical.choose hstep
          have hb_spec := Classical.choose_spec hstep
          let hrec := go fuel b hb_spec.2.1 (by omega)
          let c : ℕ → ℕ := fun i ↦ match i with | 0 => a | j + 1 => hrec.2.1 j
          ⟨hrec.1 + 1, c, rfl, hrec.2.2.2.1,
            fun i hi ↦ by
              cases i with
              | zero => dsimp only [c]; rw [hrec.2.2.1]; exact hb_spec.1
              | succ j => exact hrec.2.2.2.2.1 j (Nat.succ_lt_succ_iff.mp hi),
            fun i hi ↦ by
              cases i with
              | zero => dsimp only [c]; rw [hrec.2.2.1]; exact hb_spec.2.2.1
              | succ j => exact hrec.2.2.2.2.2.1 j (Nat.succ_lt_succ_iff.mp hi),
            fun i hi ↦ by
              cases i with
              | zero =>
                have hk_pos : 0 < hrec.1 := Nat.succ_lt_succ_iff.mp hi
                have hb_lt : b < p.length := by
                  have hlt0 : hrec.2.1 0 < hrec.2.1 1 := hrec.2.2.2.2.1 0 hk_pos
                  have hle1 : hrec.2.1 1 ≤ hrec.2.1 hrec.1 := WalkPartition.chain_mono_le hrec.2.1
                    (fun j hj ↦ (hrec.2.2.2.2.1 j hj).le) hk_pos le_rfl
                  have h0 : hrec.2.1 0 = b := hrec.2.2.1
                  have hck : hrec.2.1 hrec.1 = p.length := hrec.2.2.2.1
                  omega
                dsimp only [c]; rw [hrec.2.2.1]
                exact hb_spec.2.2.2 hb_lt
              | succ j => exact hrec.2.2.2.2.2.2 j (Nat.succ_lt_succ_iff.mp hi)⟩
    go p.length 0 (Nat.zero_le _) le_rfl

private noncomputable def signedEdgeCount {V : Type*} {G : SimpleGraph V} [DecidableEq V] :
    ∀ {u v : V}, G.Walk u v → Sym2 V → ℤ
  | _, _, .nil, _ => 0
  | u, _, .cons (v := z) _ w, e =>
    (if s(u, z) = e then if (u, z) = Quot.out e then 1 else -1 else 0) + signedEdgeCount w e

private lemma signedEdgeCount_eq_zero_of_notMem {V : Type*} {G : SimpleGraph V} [DecidableEq V] :
    ∀ {u v : V} (w : G.Walk u v) (e : Sym2 V), e ∉ w.edges → signedEdgeCount w e = 0
  | _, _, .nil, _, _ => rfl
  | u, _, .cons (v := z) _ w, e, hnot => by
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    simp [signedEdgeCount, Ne.symm hnot.1, signedEdgeCount_eq_zero_of_notMem w e hnot.2]

private lemma signedEdgeCount_append {V : Type*} {G : SimpleGraph V} [DecidableEq V] :
    ∀ {u v z : V} (w₁ : G.Walk u v) (w₂ : G.Walk v z) (e : Sym2 V),
      signedEdgeCount (w₁.append w₂) e = signedEdgeCount w₁ e + signedEdgeCount w₂ e
  | _, _, _, .nil, _, _ => by simp [signedEdgeCount]
  | _, _, _, .cons _ w₁, w₂, e => by
    simp [signedEdgeCount, signedEdgeCount_append w₁ w₂ e, add_assoc]

private lemma signedEdgeCount_reverse {V : Type*} {G : SimpleGraph V} [DecidableEq V] :
    ∀ {u v : V} (w : G.Walk u v) (e : Sym2 V),
      signedEdgeCount w.reverse e = -signedEdgeCount w e
  | _, _, .nil, _ => by simp [signedEdgeCount]
  | u, _, .cons (v := z) hadj w, e => by
    rw [Walk.reverse_cons, signedEdgeCount_append, signedEdgeCount_reverse w e]
    simp only [signedEdgeCount, add_zero]
    rw [Sym2.eq_swap]
    by_cases h1 : s(u, z) = e
    · simp only [h1, ↓reduceIte]
      rcases Sym2.eq_iff.mp (h1.trans (Quot.out_eq e).symm) with ⟨hu, hz⟩ | ⟨hu, hz⟩
      · have h2 : (u, z) = Quot.out e := Prod.ext hu hz
        have h3 : (z, u) ≠ Quot.out e := fun h ↦
          hadj.ne.symm ((congrArg Prod.fst h).trans hu.symm)
        simp [h2, h3]
      · have h2 : (z, u) = Quot.out e := Prod.ext hz hu
        have h3 : (u, z) ≠ Quot.out e := fun h ↦
          hadj.ne ((congrArg Prod.fst h).trans hz.symm)
        simp [h2, h3]
    · simp [h1]

private def faultEdgeCount {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (F : Finset (Sym2 V)) : ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := z) _ w => (if s(u, z) ∈ F then 1 else 0) + faultEdgeCount F w

private lemma faultEdgeCount_pos_of_exists {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    ∀ {u v : V} (w : G.Walk u v), (∃ e ∈ w.edges, e ∈ F) → 1 ≤ faultEdgeCount F w
  | _, _, .nil, ⟨_, h, _⟩ => by simp at h
  | u, _, .cons (v := z) _ w, ⟨e, he, heF⟩ => by
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · simp [faultEdgeCount, heF]
    · have := faultEdgeCount_pos_of_exists F w ⟨e, he', heF⟩
      simp only [faultEdgeCount]; omega

private lemma faultEdgeCount_append {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    ∀ {u v z : V} (w₁ : G.Walk u v) (w₂ : G.Walk v z),
      faultEdgeCount F (w₁.append w₂) = faultEdgeCount F w₁ + faultEdgeCount F w₂
  | _, _, _, .nil, _ => by simp [faultEdgeCount]
  | _, _, _, .cons _ w₁, w₂ => by
    simp [faultEdgeCount, faultEdgeCount_append F w₁ w₂, Nat.add_assoc]

private lemma faultEdgeCount_reverse {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (F : Finset (Sym2 V)) :
    ∀ {u v : V} (w : G.Walk u v), faultEdgeCount F w.reverse = faultEdgeCount F w
  | _, _, .nil => rfl
  | u, _, .cons (v := z) _ w => by
    rw [Walk.reverse_cons, faultEdgeCount_append, faultEdgeCount_reverse F w]
    simp [faultEdgeCount, Sym2.eq_swap, Nat.add_comm]

private lemma potential_walk_bound {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (F : Finset (Sym2 V)) (φ : V → ℤ)
    (hφ : ∀ ⦃x y : V⦄, G.Adj x y → s(x, y) ∉ F → φ y - φ x ≤ 1) :
    ∀ {u v : V} (w : G.Walk u v),
      φ v - φ u ≤ (w.length : ℤ) - (faultEdgeCount F w : ℤ) +
        ∑ e ∈ F, signedEdgeCount w e * (φ (Quot.out e).2 - φ (Quot.out e).1)
  | u, _, .nil => by simp [signedEdgeCount, faultEdgeCount]
  | u, v, .cons (v := z) hadj w => by
    have ih := potential_walk_bound F φ hφ w
    simp only [Walk.length_cons, faultEdgeCount, signedEdgeCount]
    have hsum :
        ∑ e ∈ F,
          ((if s(u, z) = e then if (u, z) = Quot.out e then (1 : ℤ) else -1 else 0) +
            signedEdgeCount w e) * (φ (Quot.out e).2 - φ (Quot.out e).1) =
          (if s(u, z) ∈ F then φ z - φ u else 0) +
            ∑ e ∈ F, signedEdgeCount w e * (φ (Quot.out e).2 - φ (Quot.out e).1) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases hmem : s(u, z) ∈ F
      · simp only [hmem, ↓reduceIte]
        rw [← Finset.add_sum_erase F _ hmem]
        have hzero : ∑ e ∈ F.erase s(u, z),
            (if s(u, z) = e then if (u, z) = Quot.out e then (1 : ℤ) else -1 else 0) *
              (φ (Quot.out e).2 - φ (Quot.out e).1) = 0 :=
          Finset.sum_eq_zero fun e he ↦ by simp [(Finset.mem_erase.mp he).1.symm]
        rw [hzero, add_zero]
        simp only [↓reduceIte]
        have hout : s((Quot.out s(u, z)).1, (Quot.out s(u, z)).2) = s(u, z) := Quot.out_eq s(u, z)
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have heq : (u, z) = Quot.out s(u, z) := Prod.ext h1.symm h2.symm
          simp [heq, h1, h2]
        · have hne : (u, z) ≠ Quot.out s(u, z) := fun h ↦
            hadj.ne ((congrArg Prod.fst h).trans h1)
          simp [hne, h1, h2]
      · simp only [hmem, ↓reduceIte]
        exact Finset.sum_eq_zero fun e he ↦ by simp [show s(u, z) ≠ e from fun h ↦ hmem (h ▸ he)]
    rw [hsum]
    by_cases hmem : s(u, z) ∈ F
    · simp only [hmem, ↓reduceIte, Nat.cast_add, Nat.cast_one]; omega
    · have hstep := hφ hadj hmem
      simp only [hmem, ↓reduceIte, Nat.cast_add, Nat.cast_zero]; omega

private lemma exists_int_relation_of_card_lt {ι E : Type*} [Fintype ι] [Fintype E]
    (hcard : Fintype.card E < Fintype.card ι) (χ : ι → E → ℤ) :
    ∃ μ : ι → ℤ, (∃ i₀ : ι, μ i₀ ≠ 0) ∧ ∀ e : E, ∑ i : ι, μ i * χ i e = 0 := by
  classical
  let χQ : ι → (E → ℚ) := fun i e ↦ (χ i e : ℚ)
  have hnot : ¬ LinearIndependent ℚ χQ := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hle
    omega
  obtain ⟨c, hsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let D : ℤ := ∏ j : ι, ((c j).den : ℤ)
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ Int.natCast_pos.mpr (c j).pos
  let μ : ι → ℤ := fun i ↦ (c i).num * ∏ j ∈ Finset.univ.erase i, ((c j).den : ℤ)
  have hμQ : ∀ i : ι, (μ i : ℚ) = (D : ℚ) * c i := fun i ↦ by
    simp only [μ, D, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((c j).den : ℚ)) (Finset.mem_univ i),
      ← Rat.mul_den_eq_num (c i)]
    ring
  refine ⟨μ, ⟨i₀, fun h0 ↦ ?_⟩, fun e ↦ ?_⟩
  · have hq0 : (μ i₀ : ℚ) = 0 := by simp [h0]
    rw [hμQ i₀] at hq0
    exact hi₀ (mul_eq_zero.mp hq0 |>.resolve_left (Int.cast_ne_zero.mpr hD_pos.ne'))
  · have hq : ((∑ i : ι, μ i * χ i e : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [hμQ, mul_assoc, ← Finset.mul_sum]
      have he0 := congr_fun hsum e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, χQ, Pi.zero_apply] at he0
      rw [he0, mul_zero]
    exact Int.cast_eq_zero.mp hq

private lemma replacement_partition_aux {V : Type*} (G : SimpleGraph V) (F : Finset (Sym2 V))
    {s t : V} (p : G.Walk s t) (hrep : IsReplacementPathFor G (F : Set (Sym2 V)) p) :
    ∃ part : WalkPartition G p,
      part.length ≤ F.card + 1 ∧ part.All (fun {_ _} sub ↦ IsShortestWalk G sub) := by
  classical
  rcases greedyShortestChain G p with ⟨m, c, hc0, hcm, hstrict, hshort, hnotshort⟩
  refine ⟨WalkPartition.ofChain p m c hc0 hcm (fun i hi ↦ (hstrict i hi).le), ?_,
    WalkPartition.all_ofChain p m c hc0 hcm (fun i hi ↦ (hstrict i hi).le) _ hshort⟩
  rw [WalkPartition.length_ofChain]
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  suffices hsub : m - 1 ≤ F.card by omega
  let U : Finset ℕ := Finset.range (m - 1)
  have hc_le : ∀ i ≤ m, c i ≤ p.length := fun i hi ↦
    (WalkPartition.chain_mono_le c (fun k hk ↦ (hstrict k hk).le) hi le_rfl).trans_eq hcm
  have hshortcut : ∀ i ∈ U, ∃ q : G.Walk (p.getVert (c i)) (p.getVert (c (i + 1) + 1)),
      q.length ≤ c (i + 1) - c i ∧ ∃ e ∈ q.edges, e ∈ F := by
    intro i hi
    have hi' : i + 1 < m := by rw [Finset.mem_range] at hi; omega
    have hci_le : c i ≤ c (i + 1) + 1 := (hstrict i (by omega)).le.trans (Nat.le_succ _)
    have hci_end : c (i + 1) + 1 ≤ p.length := by
      have h1 : c (i + 1) < c (i + 2) := hstrict (i + 1) hi'
      have h2 := hc_le (i + 2) (by omega); omega
    have hidx : c i + (c (i + 1) + 1 - c i) = c (i + 1) + 1 := by omega
    let si : G.Walk (p.getVert (c i)) (p.getVert (c (i + 1) + 1)) :=
      (walkSlice p (c i) (c (i + 1) + 1)).copy rfl (congrArg p.getVert hidx)
    obtain ⟨q₀, hq₀_len⟩ := si.reachable.exists_walk_length_eq_dist
    have hlt : q₀.length < si.length := by
      rw [hq₀_len]
      refine lt_of_le_of_ne (SimpleGraph.dist_le si) fun heq ↦ hnotshort i hi' ?_
      rw [← isShortestWalk_copy rfl (congrArg p.getVert hidx) (walkSlice p (c i) (c (i + 1) + 1))]
      exact heq.symm
    have hsi_len : si.length = c (i + 1) + 1 - c i := by
      rw [Walk.length_copy, length_walkSlice p hci_le hci_end]
    refine ⟨q₀, by omega, ?_⟩
    by_contra! hno
    have hsub_rep : IsReplacementPathFor G (F : Set (Sym2 V)) si :=
      hrep.of_isSubwalk (isSubwalk_copy rfl _ (walkSlice_isSubwalk p (c i) (c (i + 1) + 1)))
    have hle := (isReplacementPathFor_iff_forall_le _).mp hsub_rep |>.2 q₀
      (fun e he ↦ by simpa using hno e he)
    omega
  choose q hq_len hq_fault using hshortcut
  let B : ℕ → Finset (Sym2 V) := fun i ↦
    if hi : i ∈ U then (q i hi).edges.toFinset ∩ F else ∅
  have hHall : ∀ I ⊆ U, I.card ≤ (I.biUnion B).card := by
    intro I hIU
    by_contra! hlt
    let FI : Finset (Sym2 V) := I.biUnion B
    obtain ⟨μ, ⟨i₀, hi₀⟩, hrel⟩ := exists_int_relation_of_card_lt
      (by simpa [FI] using hlt : Fintype.card FI < Fintype.card I)
      (fun (i : I) (e : FI) ↦ signedEdgeCount (q i.1 (hIU i.2)) e.1)
    have hrel_F : ∀ e ∈ F, ∑ i : I, μ i * signedEdgeCount (q i.1 (hIU i.2)) e = 0 := by
      intro e heF
      by_cases he : e ∈ FI
      · exact hrel ⟨e, he⟩
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnot : e ∉ (q i.1 (hIU i.2)).edges := fun hmem ↦ he <|
          Finset.mem_biUnion.mpr ⟨i.1, i.2, by
            simp only [B, hIU i.2, ↓reduceDIte, Finset.mem_inter, List.mem_toFinset]
            exact ⟨hmem, heF⟩⟩
        rw [signedEdgeCount_eq_zero_of_notMem _ e hnot, mul_zero]
    let L : ℕ := p.length
    let H : SimpleGraph V := G.deleteEdges F
    let p' : H.Walk s t := walkToDeleteEdges F p hrep.1
    have hp'_short : IsShortestWalk H p' := by
      obtain ⟨q', hq'_len, hq'_short⟩ := hrep.2
      rw [isShortestWalk_iff, length_walkToDeleteEdges, ← hq'_len]
      exact hq'_short
    have hH_reach : ∀ t : ℕ, H.Reachable s (p.getVert t) := fun t ↦
      getVert_walkToDeleteEdges F p hrep.1 t ▸ (walkTakePrefix p' t).reachable
    have hH_dist_le_of_le : ∀ {a b : ℕ}, a ≤ b → b ≤ L →
        H.dist (p.getVert a) (p.getVert b) = b - a := fun {a b} hab hb ↦ by
      let sb : H.Walk (p'.getVert a) (p'.getVert b) :=
        (walkSlice p' a b).copy rfl (congrArg p'.getVert (Nat.add_sub_cancel' hab))
      have hshort_sub : IsShortestWalk H sb :=
        hp'_short.of_isSubwalk (isSubwalk_copy rfl _ (walkSlice_isSubwalk p' a b))
      have hlen : sb.length = b - a := by
        rw [Walk.length_copy, length_walkSlice p' hab (by simpa [p'] using hb)]
      rw [isShortestWalk_iff, hlen, getVert_walkToDeleteEdges,
        getVert_walkToDeleteEdges] at hshort_sub
      exact hshort_sub.symm
    have hH_dist_int : ∀ {a b : ℕ}, a ≤ L → b ≤ L →
        (H.dist (p.getVert a) (p.getVert b) : ℤ) = |(b : ℤ) - (a : ℤ)| := fun {a b} ha hb ↦ by
      rcases le_total a b with hab | hba
      · rw [hH_dist_le_of_le hab hb, Int.ofNat_sub hab, abs_of_nonneg (by omega)]
      · rw [H.dist_comm, hH_dist_le_of_le hba ha, Int.ofNat_sub hba, abs_of_nonpos (by omega)]
        omega
    let I_pos : Finset I := Finset.univ.filter (fun i : I ↦ μ i ≠ 0)
    have hIpos_ne : I_pos.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let imax : I := I_pos.max' hIpos_ne
    have himax_ne : μ imax ≠ 0 := (Finset.mem_filter.mp (I_pos.max'_mem hIpos_ne)).2
    have himax_le : ∀ i ∈ I_pos, i.1 ≤ imax.1 := fun i hi ↦ I_pos.le_max' i hi
    let f : ℕ → ℤ := fun j ↦ ∑ i ∈ I_pos, if c i.1 ≤ j ∧ j < c (i.1 + 1) then μ i else 0
    let dir : ℕ → ℤ := fun j ↦
      if j = c (imax.1 + 1) then (if 0 ≤ μ imax then 1 else -1) else (if 0 ≤ f j then 1 else -1)
    let φ₀ : ℕ → ℤ := fun t ↦ ∑ j ∈ Finset.range t, dir j
    have hdir_unit : ∀ j : ℕ, dir j = 1 ∨ dir j = -1 := fun j ↦ by
      dsimp only [dir]; split_ifs <;> simp
    have hφ₀_le_of_le : ∀ {a b : ℕ}, a ≤ b →
        φ₀ b - φ₀ a ≤ (b : ℤ) - (a : ℤ) ∧ φ₀ a - φ₀ b ≤ (b : ℤ) - (a : ℤ) := fun {a b} hab ↦ by
      have hsub : φ₀ b - φ₀ a = ∑ j ∈ Finset.Ico a b, dir j := by
        dsimp only [φ₀]; rw [← Finset.sum_range_add_sum_Ico dir hab]; ring
      have hub : ∑ j ∈ Finset.Ico a b, dir j ≤ ((Finset.Ico a b).card : ℤ) := by
        simpa using Finset.sum_le_card_nsmul (Finset.Ico a b) dir 1
          fun j _ ↦ by rcases hdir_unit j with h | h <;> omega
      have hlb : -((Finset.Ico a b).card : ℤ) ≤ ∑ j ∈ Finset.Ico a b, dir j := by
        have hneg : ∑ j ∈ Finset.Ico a b, (-dir j) ≤ ((Finset.Ico a b).card : ℤ) := by
          simpa using Finset.sum_le_card_nsmul (Finset.Ico a b) (fun j ↦ -dir j) 1
            fun j _ ↦ by rcases hdir_unit j with h | h <;> omega
        rw [Finset.sum_neg_distrib] at hneg; omega
      rw [Nat.card_Ico, Int.ofNat_sub hab] at hub hlb; omega
    have hφ₀_diff_le : ∀ a b : ℕ, φ₀ b - φ₀ a ≤ |(b : ℤ) - (a : ℤ)| := fun a b ↦ by
      rcases le_total a b with hab | hba
      · rw [abs_of_nonneg (by omega)]; exact (hφ₀_le_of_le hab).1
      · rw [abs_of_nonpos (by omega)]; have := (hφ₀_le_of_le hba).2; omega
    let S_idx : Finset ℕ := Finset.range (L + 1)
    have hS_ne : S_idx.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩
    let φ : V → ℤ := fun v ↦
      if H.Reachable s v then S_idx.inf' hS_ne fun t ↦ φ₀ t + (H.dist (p.getVert t) v : ℤ) else 0
    have hφ_vert : ∀ t ≤ L, φ (p.getVert t) = φ₀ t := fun t ht ↦ by
      simp only [φ, hH_reach t, ↓reduceIte]
      refine le_antisymm ?_ (Finset.le_inf' hS_ne _ fun t' ht' ↦ ?_)
      · have hle := S_idx.inf'_le (fun t' ↦ φ₀ t' + (H.dist (p.getVert t') (p.getVert t) : ℤ))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
        rwa [H.dist_self, Nat.cast_zero, add_zero] at hle
      · rw [hH_dist_int (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')) ht]
        have := hφ₀_diff_le t' t; omega
    have hφ_adj : ∀ ⦃x y : V⦄, G.Adj x y → s(x, y) ∉ F → φ y - φ x ≤ 1 := by
      intro x y hadj hnot
      have hadjH : H.Adj x y := G.deleteEdges_adj.mpr ⟨hadj, hnot⟩
      by_cases hx : H.Reachable s x
      · have hy : H.Reachable s y := hx.trans hadjH.reachable
        simp only [φ, hx, hy, ↓reduceIte]
        obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_mem_eq_inf' hS_ne
          (fun t ↦ φ₀ t + (H.dist (p.getVert t) x : ℤ))
        have hle_y := S_idx.inf'_le (fun t ↦ φ₀ t + (H.dist (p.getVert t) y : ℤ)) ht₀
        have htri : H.dist (p.getVert t₀) y ≤ H.dist (p.getVert t₀) x + 1 := by
          obtain ⟨w₀, hw₀⟩ := ((hH_reach t₀).symm.trans hx).exists_walk_length_eq_dist
          have hle := H.dist_le (w₀.concat hadjH)
          rwa [Walk.length_concat, hw₀] at hle
        omega
      · have hy : ¬ H.Reachable s y := fun hy' ↦ hx (hy'.trans hadjH.symm.reachable)
        simp only [φ, hx, hy, ↓reduceIte]; omega
    have hci_end : ∀ i : I, c (i.1 + 1) + 1 ≤ L := fun i ↦ by
      have hiU := Finset.mem_range.mp (hIU i.2)
      have h1 : c (i.1 + 1) < c (i.1 + 2) := hstrict (i.1 + 1) (by omega)
      have h2 := hc_le (i.1 + 2) (by omega); omega
    have hi_bound : ∀ i : I,
        μ i * (φ₀ (c (i.1 + 1) + 1) - φ₀ (c i.1)) ≤
          ((μ i).natAbs : ℤ) * ((q i.1 (hIU i.2)).length -
            (faultEdgeCount F (q i.1 (hIU i.2)) : ℤ)) +
            ∑ e ∈ F, (μ i * signedEdgeCount (q i.1 (hIU i.2)) e) *
              (φ (Quot.out e).2 - φ (Quot.out e).1) := fun i ↦ by
      have hci1 : c i.1 ≤ L := by
        have hiU := Finset.mem_range.mp (hIU i.2)
        have h1 : c i.1 < c (i.1 + 1) := hstrict i.1 (by omega)
        have h2 := hci_end i; omega
      rw [← hφ_vert _ hci1, ← hφ_vert _ (hci_end i)]
      rcases le_total 0 (μ i) with hpos | hneg
      · have hmul := mul_le_mul_of_nonneg_left
          (potential_walk_bound F φ hφ_adj (q i.1 (hIU i.2))) hpos
        rw [Int.natAbs_of_nonneg hpos]
        simpa [mul_add, Finset.mul_sum, mul_assoc] using hmul
      · have hwalk := potential_walk_bound F φ hφ_adj (q i.1 (hIU i.2)).reverse
        rw [Walk.length_reverse, faultEdgeCount_reverse] at hwalk
        have hmul := mul_le_mul_of_nonneg_left hwalk (by omega : 0 ≤ -μ i)
        have habs : ((μ i).natAbs : ℤ) = -μ i := Int.ofNat_natAbs_of_nonpos hneg
        rw [show (-μ i) * (φ (p.getVert (c i.1)) - φ (p.getVert (c (i.1 + 1) + 1))) =
          μ i * (φ (p.getVert (c (i.1 + 1) + 1)) - φ (p.getVert (c i.1))) by ring] at hmul
        simp_rw [mul_add, Finset.mul_sum, signedEdgeCount_reverse] at hmul
        have hsum_eq : ∑ e ∈ F, (-μ i) * (-signedEdgeCount (q i.1 (hIU i.2)) e *
            (φ (Quot.out e).2 - φ (Quot.out e).1)) =
            ∑ e ∈ F, (μ i * signedEdgeCount (q i.1 (hIU i.2)) e) *
              (φ (Quot.out e).2 - φ (Quot.out e).1) := Finset.sum_congr rfl fun e _ ↦ by ring
        rw [habs]; rw [hsum_eq] at hmul; exact hmul
    have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi_bound i
    have hrhs_eq : ∑ i : I, (((μ i).natAbs : ℤ) * ((q i.1 (hIU i.2)).length -
        (faultEdgeCount F (q i.1 (hIU i.2)) : ℤ)) +
        ∑ e ∈ F, (μ i * signedEdgeCount (q i.1 (hIU i.2)) e) *
          (φ (Quot.out e).2 - φ (Quot.out e).1)) =
        ∑ i : I, ((μ i).natAbs : ℤ) * ((q i.1 (hIU i.2)).length -
          (faultEdgeCount F (q i.1 (hIU i.2)) : ℤ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have hzero : ∑ e ∈ F, ∑ i : I,
          (μ i * signedEdgeCount (q i.1 (hIU i.2)) e) *
            (φ (Quot.out e).2 - φ (Quot.out e).1) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by rw [← Finset.sum_mul, hrel_F e he, zero_mul]
      rw [hzero, add_zero]
    have hseg_sum : ∀ i ∈ I_pos,
        ∑ j ∈ Finset.Ico (c i.1) (c (i.1 + 1)), μ i * dir j =
          ((c (i.1 + 1) - c i.1 : ℕ) : ℤ) * ((μ i).natAbs : ℤ) := fun i hi ↦ by
      have hterm : ∀ j ∈ Finset.Ico (c i.1) (c (i.1 + 1)), μ i * dir j = ((μ i).natAbs : ℤ) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hle_max := himax_le i hi
        have hc_max := WalkPartition.chain_mono_le c (fun k hk ↦ (hstrict k hk).le)
          (by omega : i.1 + 1 ≤ imax.1 + 1)
          (by have := Finset.mem_range.mp (hIU imax.2); omega)
        have hf_eq : f j = μ i := by
          dsimp only [f]
          rw [← Finset.add_sum_erase I_pos _ hi]
          have hzero : ∑ i' ∈ I_pos.erase i,
              (if c i'.1 ≤ j ∧ j < c (i'.1 + 1) then μ i' else 0) = 0 :=
            Finset.sum_eq_zero fun i' hi' ↦ by
              have hval_ne : i'.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hi').1 (Subtype.ext h)
              have hdisj : ¬ (c i'.1 ≤ j ∧ j < c (i'.1 + 1)) := by
                rintro ⟨h1, h2⟩
                rcases lt_or_gt_of_ne hval_ne with hlt | hgt
                · have := WalkPartition.chain_mono_le c (fun k hk ↦ (hstrict k hk).le)
                    (by omega : i'.1 + 1 ≤ i.1) (by have := Finset.mem_range.mp (hIU i.2); omega)
                  omega
                · have := WalkPartition.chain_mono_le c (fun k hk ↦ (hstrict k hk).le)
                    (by omega : i.1 + 1 ≤ i'.1) (by have := Finset.mem_range.mp (hIU i'.2); omega)
                  omega
              simp [hdisj]
          simp [hzero, hj.1, hj.2]
        dsimp only [dir]
        split_ifs with hcmp h0 h0
        · omega
        · omega
        · rw [hf_eq] at h0; rw [mul_one, Int.natAbs_of_nonneg h0]
        · rw [hf_eq] at h0; rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, Int.nsmul_eq_mul]
    have hsplit_seg : ∀ i : I, c i.1 < c (i.1 + 1) →
        φ₀ (c (i.1 + 1) + 1) - φ₀ (c i.1) =
          (∑ j ∈ Finset.Ico (c i.1) (c (i.1 + 1)), dir j) + dir (c (i.1 + 1)) := fun i hlt ↦ by
      dsimp only [φ₀]; rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico dir hlt.le]; ring
    have hi_lower_all : ∀ i : I,
        ((c (i.1 + 1) - c i.1 : ℕ) : ℤ) * ((μ i).natAbs : ℤ) - ((μ i).natAbs : ℤ) ≤
          μ i * (φ₀ (c (i.1 + 1) + 1) - φ₀ (c i.1)) := fun i ↦ by
      by_cases hi : i ∈ I_pos
      · have hiU := Finset.mem_range.mp (hIU i.2)
        rw [hsplit_seg i (hstrict i.1 (by omega)), mul_add, Finset.mul_sum, hseg_sum i hi]
        rcases hdir_unit (c (i.1 + 1)) with h1 | h1 <;> rw [h1] <;>
          rcases le_total 0 (μ i) with hpos | hneg
        · rw [Int.natAbs_of_nonneg hpos]; omega
        · rw [Int.ofNat_natAbs_of_nonpos hneg]; omega
        · rw [Int.natAbs_of_nonneg hpos]; omega
        · rw [Int.ofNat_natAbs_of_nonpos hneg]; omega
      · have h0 : μ i = 0 := by simpa [I_pos] using hi
        simp [h0]
    have himax_eq :
        ((c (imax.1 + 1) - c imax.1 : ℕ) : ℤ) * ((μ imax).natAbs : ℤ) + ((μ imax).natAbs : ℤ) =
          μ imax * (φ₀ (c (imax.1 + 1) + 1) - φ₀ (c imax.1)) := by
      have himax_mem' : imax ∈ I_pos := I_pos.max'_mem hIpos_ne
      have hiU := Finset.mem_range.mp (hIU imax.2)
      rw [hsplit_seg imax (hstrict imax.1 (by omega)), mul_add, Finset.mul_sum,
        hseg_sum imax himax_mem', show dir (c (imax.1 + 1)) = if 0 ≤ μ imax then 1 else -1 from
        by dsimp only [dir]; simp]
      split_ifs with h0
      · rw [mul_one, Int.natAbs_of_nonneg h0]
      · rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]
    have hlhs_strict :
        ∑ i : I, (((c (i.1 + 1) - c i.1 : ℕ) : ℤ) * ((μ i).natAbs : ℤ) - ((μ i).natAbs : ℤ)) <
          ∑ i : I, μ i * (φ₀ (c (i.1 + 1) + 1) - φ₀ (c i.1)) := by
      refine Finset.sum_lt_sum (fun i _ ↦ hi_lower_all i) ⟨imax, Finset.mem_univ imax, ?_⟩
      rw [← himax_eq]
      have hpos : (0 : ℤ) < ((μ imax).natAbs : ℤ) :=
        Int.natCast_pos.mpr (Int.natAbs_pos.mpr himax_ne)
      omega
    have hrhs_le :
        ∑ i : I, ((μ i).natAbs : ℤ) * ((q i.1 (hIU i.2)).length -
          (faultEdgeCount F (q i.1 (hIU i.2)) : ℤ)) ≤
          ∑ i : I, (((c (i.1 + 1) - c i.1 : ℕ) : ℤ) * ((μ i).natAbs : ℤ) -
            ((μ i).natAbs : ℤ)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlen := hq_len i.1 (hIU i.2)
      have hfc := faultEdgeCount_pos_of_exists F (q i.1 (hIU i.2)) (hq_fault i.1 (hIU i.2))
      have hmul := mul_le_mul_of_nonneg_left
        (by omega : ((q i.1 (hIU i.2)).length : ℤ) - (faultEdgeCount F (q i.1 (hIU i.2)) : ℤ) ≤
          ((c (i.1 + 1) - c i.1 : ℕ) : ℤ) - 1)
        (Int.natCast_nonneg (μ i).natAbs)
      linarith
    rw [hrhs_eq] at hsum_ineq
    linarith
  let B' : U → Finset (Sym2 V) := fun i ↦ (q i.1 i.2).edges.toFinset ∩ F
  have hHall' : ∀ s : Finset U, s.card ≤ (s.biUnion B').card := fun s ↦ by
    have hsub : s.image Subtype.val ⊆ U := Finset.image_subset_iff.mpr fun i _ ↦ i.2
    have hcard_eq : (s.image Subtype.val).card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hbi : (s.image Subtype.val).biUnion B = s.biUnion B' := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_image, B, B']
      constructor
      · rintro ⟨x, ⟨i, his, rfl⟩, he⟩
        simp only [i.2, ↓reduceDIte] at he
        exact ⟨i, his, he⟩
      · rintro ⟨i, his, he⟩
        exact ⟨i.1, ⟨i, his, rfl⟩, by simpa [i.2] using he⟩
    rw [← hcard_eq, ← hbi]
    exact hHall (s.image Subtype.val) hsub
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (t := B')).mp hHall'
  have himg_sub : (Finset.univ : Finset U).image g ⊆ F := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_inter.mp (hg_mem i)).2
  have hcard_le : U.card ≤ F.card := calc
    U.card = Fintype.card U := (Fintype.card_coe U).symm
    _ = ((Finset.univ : Finset U).image g).card :=
      (Finset.card_image_of_injective Finset.univ hg_inj).symm
    _ ≤ F.card := Finset.card_le_card himg_sub
  simpa [U] using hcard_le

/-- **Original Restoration Lemma**: In any simple graph `G`,
every `f`-fault replacement path `p : G.Walk s t` can be partitioned into `f + 1` subpaths that
are each shortest paths in `G`. -/
theorem baseline_restoration {V : Type*} (G : SimpleGraph V) (f : ℕ)
    {s t : V} (p : G.Walk s t) (hp : IsFaultReplacementPath G f p) :
    ∃ part : WalkPartition G p,
      part.length = f + 1 ∧ part.All (fun {_ _} sub ↦ IsShortestWalk G sub) := by
  obtain ⟨F, hF_card, _, hrep⟩ := hp
  obtain ⟨part, hlen, hall⟩ := replacement_partition_aux G F p hrep
  have hle : part.length ≤ f + 1 := hlen.trans (Nat.add_le_add_right hF_card 1)
  refine ⟨part.padNil (f + 1 - part.length), ?_, hall.padNil (fun a ↦ isShortestWalk_nil a) _⟩
  rw [WalkPartition.length_padNil]
  omega

/-- Relative to `f` faults, `(f + 1, 0)` is restorable in `IsRestorableNat` in every
universe `u`. -/
theorem isRestorableNat_add_one_zero (f : ℕ) : IsRestorableNat.{u} f (f + 1) 0 := by
  intro V G s t p hp
  obtain ⟨part, hlen, hall⟩ := baseline_restoration G f p hp
  exact ⟨part, hlen, hall.mono fun sub hsub ↦
    (isIntFaultReplacementPath_natCast G 0 sub).mpr
      ((isFaultReplacementPath_zero_iff sub).mpr hsub)⟩

/-- Relative to `f` faults, `(f + 1, 0)` is restorable in `IsRestorable` in every
universe `u`. -/
theorem isRestorable_add_one_zero (f : ℕ) : IsRestorable.{u} f (f + 1) 0 :=
  isRestorableNat_add_one_zero.{u} f

private def WalkPartition.mapHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : ∀ {s t : V} {p : G.Walk s t}, WalkPartition G p → WalkPartition H (p.map f)
  | _, _, _, .nil s => (WalkPartition.nil (f s)).cast rfl
  | _, _, _, @WalkPartition.cons _ _ _ m _ sub rest tail =>
    (WalkPartition.cons (sub.map f) (tail.mapHom f)).cast (Walk.map_append f sub rest).symm

private lemma WalkPartition.length_mapHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) :
    ∀ {s t : V} {p : G.Walk s t} (pw : WalkPartition G p),
      (pw.mapHom f).length = pw.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ tail => by
    rw [WalkPartition.mapHom, WalkPartition.length_cast, WalkPartition.length,
      WalkPartition.length_mapHom f tail, WalkPartition.length]

private lemma all_mapHom_fault {V : Type*} (G : SimpleGraph V) (F₁ : Finset (Sym2 V))
    {k : ℕ} (hF₁_le : F₁.card ≤ k) (hF₁_edge : ∀ e ∈ F₁, e ∈ G.edgeSet) :
    ∀ {a b : V} {w : (G.deleteEdges (F₁ : Set (Sym2 V))).Walk a b}
      (pw : WalkPartition (G.deleteEdges (F₁ : Set (Sym2 V))) w),
      pw.All (fun {_ _} sub ↦ IsShortestWalk (G.deleteEdges (F₁ : Set (Sym2 V))) sub) →
        (pw.mapHom (Hom.ofLE (G.deleteEdges_le (F₁ : Set (Sym2 V))))).All
          (fun {_ _} sub ↦ IsFaultReplacementPath G k sub)
  | _, _, _, .nil _, _ => trivial
  | _, _, _, .cons sub tail, h => by
    rw [WalkPartition.mapHom, WalkPartition.all_cast, WalkPartition.all_cons]
    have hsub := ((WalkPartition.all_cons _ sub tail).mp h).1
    have htail := ((WalkPartition.all_cons _ sub tail).mp h).2
    refine ⟨⟨F₁, hF₁_le, hF₁_edge, ?_⟩, all_mapHom_fault G F₁ hF₁_le hF₁_edge tail htail⟩
    rw [isReplacementPathFor_iff_forall_le]
    refine ⟨walkOfDeleteEdges_avoids (F₁ : Set (Sym2 V)) sub, fun r hr ↦ ?_⟩
    rw [Walk.length_map, ← length_walkToDeleteEdges (F₁ : Set (Sym2 V)) r hr]
    exact hsub ▸ SimpleGraph.dist_le (walkToDeleteEdges (F₁ : Set (Sym2 V)) r hr)

/-- **Additive Tradeoff Corollary**: For any simple graph `G`
and any `k ≤ f`, every `f`-fault replacement path `p : G.Walk s t` can be partitioned into at
most `k + 1` subpaths that are each `(f - k)`-fault replacement paths in `G`. -/
theorem additive_restoration_tradeoff {V : Type*} (G : SimpleGraph V) {f k : ℕ} (hkf : k ≤ f)
    {s t : V} (p : G.Walk s t) (hp : IsFaultReplacementPath G f p) :
    ∃ part : WalkPartition G p,
      part.length ≤ k + 1 ∧
        part.All (fun {_ _} sub ↦ IsFaultReplacementPath G (f - k) sub) := by
  classical
  obtain ⟨F, hF_card, hF_sub, hrep⟩ := hp
  obtain ⟨F₁, hF₁_sub, hF₁_card⟩ := Finset.exists_subset_card_eq (min_le_left F.card (f - k))
  let F₂ : Finset (Sym2 V) := F \ F₁
  have hF₁_le : F₁.card ≤ f - k := hF₁_card.trans_le (min_le_right _ _)
  have hF₂_le : F₂.card ≤ k := by rw [Finset.card_sdiff_of_subset hF₁_sub, hF₁_card]; omega
  let G₁ : SimpleGraph V := G.deleteEdges (F₁ : Set (Sym2 V))
  have hp_avoid1 : ∀ e ∈ p.edges, e ∉ (F₁ : Set (Sym2 V)) :=
    fun e he he1 ↦ hrep.1 e he (hF₁_sub he1)
  let p₁ : G₁.Walk s t := walkToDeleteEdges (F₁ : Set (Sym2 V)) p hp_avoid1
  have hrep₁ : IsReplacementPathFor G₁ (F₂ : Set (Sym2 V)) p₁ := by
    rw [isReplacementPathFor_iff_forall_le]
    refine ⟨fun e he he2 ↦ ?_, fun r₁ hr₁ ↦ ?_⟩
    · rw [edges_walkToDeleteEdges] at he
      exact hrep.1 e he (Finset.sdiff_subset he2)
    · let r : G.Walk s t := walkOfDeleteEdges (F₁ : Set (Sym2 V)) r₁
      have hr_avoid : ∀ e ∈ r.edges, e ∉ (F : Set (Sym2 V)) := fun e he heF ↦ by
        by_cases he1 : e ∈ F₁
        · exact walkOfDeleteEdges_avoids (F₁ : Set (Sym2 V)) r₁ e he he1
        · exact hr₁ e (by simpa [r] using he) (Finset.mem_sdiff.mpr ⟨heF, he1⟩)
      simpa [p₁, r] using (isReplacementPathFor_iff_forall_le p).mp hrep |>.2 r hr_avoid
  obtain ⟨part₁, hlen₁, hall₁⟩ := replacement_partition_aux G₁ F₂ p₁ hrep₁
  let fHom : G₁ →g G := Hom.ofLE (G.deleteEdges_le (F₁ : Set (Sym2 V)))
  have hmap_eq : p₁.map fHom = p := map_walkToDeleteEdges (F₁ : Set (Sym2 V)) p hp_avoid1
  exact ⟨(part₁.mapHom fHom).cast hmap_eq,
    by rw [WalkPartition.length_cast, WalkPartition.length_mapHom]; exact hlen₁.trans (by omega),
    (WalkPartition.all_cast _ hmap_eq _).mpr
      (all_mapHom_fault G F₁ hF₁_le (fun e he ↦ hF_sub e (hF₁_sub he)) part₁ hall₁)⟩

/-- Relative to `f` faults, `(k + 1, f - k)` is restorable in `IsRestorableNat` whenever
`k ≤ f`. -/
theorem isRestorableNat_additive_tradeoff {f k : ℕ} (hkf : k ≤ f) :
    IsRestorableNat.{u} f (k + 1) (f - k) := by
  intro V G s t p hp
  obtain ⟨part, hlen, hall⟩ := additive_restoration_tradeoff G hkf p hp
  have hnil : ∀ a : V, IsIntFaultReplacementPath G ((f - k : ℕ) : ℤ) (Walk.nil : G.Walk a a) :=
    fun a ↦ (isIntFaultReplacementPath_natCast G (f - k) _).mpr (isFaultReplacementPath_nil G _ a)
  have hall' : part.All (fun {_ _} sub ↦ IsIntFaultReplacementPath G ((f - k : ℕ) : ℤ) sub) :=
    hall.mono fun sub hsub ↦ (isIntFaultReplacementPath_natCast G (f - k) sub).mpr hsub
  refine ⟨part.padNil (k + 1 - part.length), ?_, hall'.padNil hnil _⟩
  rw [WalkPartition.length_padNil]
  omega

/-- Relative to `f` faults, `(k + 1, f - k)` is restorable in `IsRestorable` whenever
`k ≤ f`. -/
theorem isRestorable_additive_tradeoff {f k : ℕ} (hkf : k ≤ f) :
    IsRestorable.{u} f (k + 1) ((f - k : ℕ) : ℤ) :=
  isRestorableNat_additive_tradeoff.{u} hkf

end BaselineRestoration

end

end Papers.arxiv_2309_07964
