module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.KuratowskiSwitch
public import Papers.arxiv_2312_09999.Prelim

import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Path Decomposition and Subclaims 6.1–6.2 for Claim 6

Develops walk-slicing utilities (`walkTake`, `walkDrop`, `walkSeg`) and formalizes the path
arguments in the proof of Claim 6 of Győri–Li–Salia–Tompkins–Varga–Zhu
(`arXiv:2312.09999v1`):

* Subclaim 6.1: `clEquiv_mod_four` and `clEquiv` — any two vertex-disjoint
  paths between two extremal good cuts $\{x_1, y_1\}$ and $\{x_2, y_2\}$ have total length in the
  fixed residue class modulo $4$ determined by the $T_1 / T_2$ types of the two sides.
* Subclaim 6.2: `clNoComponent` — every vertex of $G$ lies in
  $H_1 \cup H_2 \cup V(P^x) \cup V(P^y)$.
* Minimality consequences: `adj_getVert_eq_succ_of_min_paths` (chordlessness of $P^x$ and $P^y$)
  and `not_crossed_of_min_paths` (no crossed edges between $P^x$ and $P^y$).

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 513–541:
  Subclaim 6.1 (`\label{ClEquiv}`, lines 515–521), Subclaim 6.2 (`\label{ClNoComponent}`, lines
  523–533), and the non-crossing step of Subclaim 6.3 (`\label{ClTwoEdge}`, line 540).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Indexed Walk Slicing (`walkTake`, `walkDrop`, `walkSeg`) -/

section WalkSlicing
variable {V : Type*} {G : SimpleGraph V}

/-- Prefix of a walk `p` of length `min k p.length`, ending at `p.getVert k`. -/
def walkTake : ∀ {a b : V} (p : G.Walk a b) (k : ℕ), G.Walk a (p.getVert k)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h q, k + 1 => .cons h (walkTake q k)

/-- Suffix of a walk `p` starting at `p.getVert k`. -/
def walkDrop : ∀ {a b : V} (p : G.Walk a b) (k : ℕ), G.Walk (p.getVert k) b
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, 0 => .cons h q
  | _, _, .cons _ q, k + 1 => walkDrop q k

lemma walkTake_length {a b : V} (p : G.Walk a b) (k : ℕ) :
    (walkTake p k).length = min k p.length := by
  induction p generalizing k with
  | nil => simp [walkTake]
  | cons _ q ih => cases k with | zero => rfl | succ k => simp [walkTake, ih]

lemma walkTake_length_of_le {a b : V} (p : G.Walk a b) {k : ℕ} (hk : k ≤ p.length) :
    (walkTake p k).length = k := by
  rw [walkTake_length, Nat.min_eq_left hk]

lemma walkDrop_length {a b : V} (p : G.Walk a b) (k : ℕ) :
    (walkDrop p k).length = p.length - k := by
  induction p generalizing k with
  | nil => simp [walkDrop]
  | cons _ q ih => cases k with | zero => rfl | succ k => simp [walkDrop, ih]

lemma walkTake_append_walkDrop {a b : V} (p : G.Walk a b) (k : ℕ) :
    (walkTake p k).append (walkDrop p k) = p := by
  induction p generalizing k with
  | nil => rfl
  | cons _ q ih => cases k with | zero => rfl | succ k => simp [walkTake, walkDrop, ih]

lemma walkTake_isPath {a b : V} {p : G.Walk a b} (hp : p.IsPath) (k : ℕ) :
    (walkTake p k).IsPath :=
  (walkTake_append_walkDrop p k ▸ hp).of_append_left

lemma walkDrop_isPath {a b : V} {p : G.Walk a b} (hp : p.IsPath) (k : ℕ) :
    (walkDrop p k).IsPath :=
  (walkTake_append_walkDrop p k ▸ hp).of_append_right

lemma walkTake_getVert {a b : V} (p : G.Walk a b) {k t : ℕ} (ht : t ≤ k) :
    (walkTake p k).getVert t = p.getVert t := by
  induction p generalizing k t with
  | nil => simp [walkTake]
  | cons _ q ih =>
    cases k with
    | zero => cases Nat.eq_zero_of_le_zero ht; rfl
    | succ k => cases t with | zero => rfl | succ t => exact ih (Nat.le_of_succ_le_succ ht)

lemma walkDrop_getVert {a b : V} (p : G.Walk a b) (k t : ℕ) :
    (walkDrop p k).getVert t = p.getVert (k + t) := by
  induction p generalizing k t with
  | nil => simp [walkDrop]
  | cons _ q ih =>
    cases k with
    | zero => rw [zero_add]; rfl
    | succ k => simpa [walkDrop, Nat.succ_add] using ih k t

lemma mem_support_walkTake_iff {a b : V} (p : G.Walk a b) {k : ℕ} (hk : k ≤ p.length) {z : V} :
    z ∈ (walkTake p k).support ↔ ∃ t ≤ k, p.getVert t = z := by
  rw [Walk.mem_support_iff_exists_getVert, walkTake_length_of_le p hk]
  exact ⟨fun ⟨t, htz, ht⟩ ↦ ⟨t, ht, (walkTake_getVert p ht).symm.trans htz⟩,
    fun ⟨t, ht, htz⟩ ↦ ⟨t, (walkTake_getVert p ht).trans htz, ht⟩⟩

lemma mem_support_walkDrop_iff {a b : V} (p : G.Walk a b) {k : ℕ} (hk : k ≤ p.length) {z : V} :
    z ∈ (walkDrop p k).support ↔ ∃ t, k ≤ t ∧ t ≤ p.length ∧ p.getVert t = z := by
  rw [Walk.mem_support_iff_exists_getVert, walkDrop_length]
  refine ⟨fun ⟨m, hmz, hm⟩ ↦ ⟨k + m, Nat.le_add_right k m, by omega,
      (walkDrop_getVert p k m).symm.trans hmz⟩,
    fun ⟨t, hkt, htl, htz⟩ ↦ ⟨t - k, ?_, by omega⟩⟩
  rw [walkDrop_getVert, Nat.add_sub_of_le hkt]; exact htz

lemma walkTake_support_subset {a b : V} (p : G.Walk a b) (k : ℕ) {z : V}
    (hz : z ∈ (walkTake p k).support) : z ∈ p.support := by
  rw [← walkTake_append_walkDrop p k, Walk.mem_support_append_iff]; exact Or.inl hz

lemma walkDrop_support_subset {a b : V} (p : G.Walk a b) (k : ℕ) {z : V}
    (hz : z ∈ (walkDrop p k).support) : z ∈ p.support := by
  rw [← walkTake_append_walkDrop p k, Walk.mem_support_append_iff]; exact Or.inr hz

/-- Subwalk of `p` from `p.getVert i` to `p.getVert j` for `i ≤ j ≤ p.length`. -/
def walkSeg {a b : V} (p : G.Walk a b) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  (walkTake (walkDrop p i) (j - i)).copy rfl
    (by rw [walkDrop_getVert, Nat.add_sub_of_le hij])

lemma walkSeg_length {a b : V} (p : G.Walk a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    (walkSeg p i j hij).length = j - i := by
  simp only [walkSeg, Walk.length_copy, walkTake_length, walkDrop_length]; omega

lemma walkSeg_isPath {a b : V} {p : G.Walk a b} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) :
    (walkSeg p i j hij).IsPath :=
  (Walk.isPath_copy ..).mpr (walkTake_isPath (walkDrop_isPath hp i) (j - i))

lemma mem_support_walkSeg_iff {a b : V} (p : G.Walk a b) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) {z : V} :
    z ∈ (walkSeg p i j hij).support ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ p.getVert t = z := by
  simp only [walkSeg, Walk.support_copy]
  rw [mem_support_walkTake_iff (walkDrop p i) (by rw [walkDrop_length]; omega)]
  refine ⟨fun ⟨m, hm, hmz⟩ ↦ ⟨i + m, Nat.le_add_right i m, by omega,
      (walkDrop_getVert p i m).symm.trans hmz⟩,
    fun ⟨t, hit, htj, htz⟩ ↦ ⟨t - i, by omega, ?_⟩⟩
  rw [walkDrop_getVert, Nat.add_sub_of_le hit]; exact htz

lemma getVert_eq_iff_of_isPath {a b : V} {p : G.Walk a b} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) : p.getVert i = p.getVert j ↔ i = j :=
  ⟨fun h ↦ hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) h, congrArg p.getVert⟩

end WalkSlicing

/-! ### 2. Disjoint Paths Avoid Separated Sides & Subclaim 6.1 -/

section SubclaimEquiv
variable {V : Type*}

private lemma walk_exists_first_outside {G : SimpleGraph V} {U : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ u ∈ p.support, u ∈ U ∧ ∃ v ∈ p.support, v ∉ U ∧ G.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ U
    · obtain ⟨u, huq, huU, v, hvq, hvU, huv⟩ := ih hy hb
      exact ⟨u, List.mem_cons_of_mem x huq, huU, v, List.mem_cons_of_mem x hvq, hvU, huv⟩
    · exact ⟨x, Walk.start_mem_support _, ha, y, List.mem_cons_of_mem x (Walk.start_mem_support q),
        hy, hxy⟩

/-- Any simple path from `x₁` to `x₂` vertex-disjoint from a path containing `y₁` cannot visit a
vertex set `U₁` separated from the rest of `G` by `{x₁, y₁}` when `x₁, y₁, x₂ ∉ U₁`. -/
lemma disjoint_path_notMem_sep {G : SimpleGraph V} {x₁ y₁ x₂ y₂ : V} {U₁ : Set V}
    (hx₁U : x₁ ∉ U₁) (hx₂U : x₂ ∉ U₁)
    (hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁)
    {p₁ : G.Walk x₁ x₂} {p₂ : G.Walk y₁ y₂} (hp₁ : p₁.IsPath)
    (hdisj : ∀ z ∈ p₁.support, z ∉ p₂.support) :
    ∀ z ∈ p₁.support, z ∉ U₁ := by
  intro z hzp₁ hzU₁
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hzp₁
  have hk0 : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    subst this; exact hx₁U (by simpa using hzU₁)
  let q := walkDrop p₁ k
  obtain ⟨u, huq, huU, v, hvq, hvU, huv⟩ := walk_exists_first_outside q hzU₁ hx₂U
  rcases hsep₁ u huU v huv with hv | hvx₁ | hvy₁
  · exact hvU hv
  · rw [mem_support_walkDrop_iff p₁ hk] at hvq
    obtain ⟨t, hkt, htl, htv⟩ := hvq
    have h0t : t = 0 := (getVert_eq_iff_of_isPath hp₁ htl (Nat.zero_le _)).mp
      (htv.trans (hvx₁.trans p₁.getVert_zero.symm))
    omega
  · exact hdisj v (walkDrop_support_subset p₁ k hvq) (hvy₁ ▸ Walk.start_mem_support p₂)

private lemma exists_cycle_of_disjoint_paths_and_side_paths {G : SimpleGraph V}
    {x₁ y₁ x₂ y₂ : V} {U₁ U₂ : Set V} (hx₁y₁ : x₁ ≠ y₁)
    (hx₁U₁ : x₁ ∉ U₁) (hx₂U₁ : x₂ ∉ U₁) (hy₁U₁ : y₁ ∉ U₁) (hy₂U₁ : y₂ ∉ U₁)
    (hx₁U₂ : x₁ ∉ U₂) (hx₂U₂ : x₂ ∉ U₂) (hy₁U₂ : y₁ ∉ U₂) (hy₂U₂ : y₂ ∉ U₂)
    (hUdisj : Disjoint U₁ U₂)
    (hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁)
    (hsep₂ : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ∈ U₂ ∨ v = x₂ ∨ v = y₂)
    {p₁ : G.Walk x₁ x₂} {p₂ : G.Walk y₁ y₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ z ∈ p₁.support, z ∉ p₂.support)
    {q₁ : G.Walk x₁ y₁} {q₂ : G.Walk x₂ y₂} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hq₁S : ∀ z ∈ q₁.support, z ∈ U₁ ∨ z = x₁ ∨ z = y₁)
    (hq₂S : ∀ z ∈ q₂.support, z ∈ U₂ ∨ z = x₂ ∨ z = y₂)
    (hlen : 2 ≤ p₁.length + p₂.length + q₂.length ∨ 2 ≤ q₁.length) :
    ∃ c : G.Walk x₁ x₁, c.IsCycle ∧
      c.length = p₁.length + p₂.length + q₁.length + q₂.length := by
  have hp₁U₁ : ∀ z ∈ p₁.support, z ∉ U₁ :=
    disjoint_path_notMem_sep hx₁U₁ hx₂U₁ hsep₁ hp₁ hdisj
  have hp₂U₁ : ∀ z ∈ p₂.support, z ∉ U₁ :=
    disjoint_path_notMem_sep hy₁U₁ hy₂U₁ (fun u hu v huv ↦ (hsep₁ u hu v huv).imp_right Or.symm)
      hp₂ (fun z hz2 hz1 ↦ hdisj z hz1 hz2)
  have hp₁U₂ : ∀ z ∈ p₁.support, z ∉ U₂ := fun z hz ↦
    disjoint_path_notMem_sep (p₂ := p₂.reverse) hx₂U₂ hx₁U₂ hsep₂ hp₁.reverse
      (fun w hw1 hw2 ↦ hdisj w (by simpa using hw1) (by simpa using hw2))
      z (by simpa using hz)
  have hp₂U₂ : ∀ z ∈ p₂.support, z ∉ U₂ := fun z hz ↦
    disjoint_path_notMem_sep (p₂ := p₁.reverse) hy₂U₂ hy₁U₂
      (fun u hu v huv ↦ (hsep₂ u hu v huv).imp_right Or.symm)
      hp₂.reverse (fun w hw2 hw1 ↦ hdisj w (by simpa using hw1) (by simpa using hw2))
      z (by simpa using hz)
  have h1q₂ : ∀ z ∈ p₁.support, z ∈ q₂.support → z = x₂ := fun z hz1 hzq ↦ by
    rcases hq₂S z hzq with hU | hx | hy
    · exact (hp₁U₂ z hz1 hU).elim
    · exact hx
    · exact (hdisj z hz1 (hy ▸ Walk.end_mem_support p₂)).elim
  have hp1q2 : (p₁.append q₂).IsPath := isPath_append_of_support_inter hp₁ hq₂ h1q₂
  let w₁ : G.Walk x₁ y₁ := (p₁.append q₂).append p₂.reverse
  have hw₁ : w₁.IsPath := isPath_append_of_support_inter hp1q2 hp₂.reverse fun z hzw hzp2 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hzp2
    rcases (Walk.mem_support_append_iff p₁ q₂).mp hzw with hz1 | hzq2
    · exact (hdisj z hz1 hzp2).elim
    · rcases hq₂S z hzq2 with hU | hx | hy
      · exact (hp₂U₂ z hzp2 hU).elim
      · exact (hdisj z (hx ▸ Walk.end_mem_support p₁) hzp2).elim
      · exact hy
  have hintern : ∀ z ∈ w₁.support, z ∈ q₁.support → z = x₁ ∨ z = y₁ := fun z hzw hzq1 ↦ by
    rcases hq₁S z hzq1 with hzU₁ | rfl | rfl
    · exfalso
      simp only [w₁, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzw
      rcases hzw with (hz1 | hzq2) | hz2
      · exact hp₁U₁ z hz1 hzU₁
      · rcases hq₂S z hzq2 with hzU₂ | rfl | rfl
        · exact Set.disjoint_left.mp hUdisj hzU₁ hzU₂
        · exact hx₂U₁ hzU₁
        · exact hy₂U₁ hzU₁
      · exact hp₂U₁ z hz2 hzU₁
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hw₁_len : w₁.length = p₁.length + q₂.length + p₂.length := by
    simp [w₁, Walk.length_append, Walk.length_reverse]
  have hne : w₁ ≠ q₁ := by
    rcases hlen with h | h
    · exact ne_of_two_le_length_of_internallyDisjoint hw₁ (by omega) hintern
    · exact (ne_of_two_le_length_of_internallyDisjoint hq₁ h
        (fun z hz1 hz2 ↦ hintern z hz2 hz1)).symm
  refine ⟨w₁.append q₁.reverse,
    isCycle_append_reverse_of_internallyDisjoint hx₁y₁ hw₁ hq₁ hne hintern, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse, hw₁_len]; omega

/-- Residue-class form of **Subclaim 6.1**: if $G$ has no $(0 \bmod 4)$-cycle
and $U_1, U_2$ are disjoint separated sides on $\{x_1, y_1\}$ and $\{x_2, y_2\}$ with $T_1 / T_2$
constructions, then for any two vertex-disjoint paths $p_1 : x_1 \leadsto x_2$,
$p_2 : y_1 \leadsto y_2$, the total length $|p_1| + |p_2|$ satisfies
$|p_1| + |p_2| \equiv 3 \pmod 4$ when both sides have the same type ($T_1/T_1$ or $T_2/T_2$) and
$|p_1| + |p_2| \equiv 1 \pmod 4$ when one side is $T_1$ and the other is $T_2$. -/
theorem clEquiv_mod_four {G : SimpleGraph V} (hcyc : ¬ HasCycleDivFour G)
    {x₁ y₁ x₂ y₂ : V} {U₁ U₂ : Set V} (hx₁y₁ : x₁ ≠ y₁)
    (hx₁U₁ : x₁ ∉ U₁) (hx₂U₁ : x₂ ∉ U₁) (hy₁U₁ : y₁ ∉ U₁) (hy₂U₁ : y₂ ∉ U₁)
    (hx₁U₂ : x₁ ∉ U₂) (hx₂U₂ : x₂ ∉ U₂) (hy₁U₂ : y₁ ∉ U₂) (hy₂U₂ : y₂ ∉ U₂)
    (hUdisj : Disjoint U₁ U₂)
    (hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁)
    (hsep₂ : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ∈ U₂ ∨ v = x₂ ∨ v = y₂)
    {a₁ a₂ : ℕ} (ha₁ : a₁ = 1 ∨ a₁ = 3) (ha₂ : a₂ = 1 ∨ a₂ = 3)
    (hQ₁ : ∃ (q₁a q₁b : G.Walk x₁ y₁), q₁a.IsPath ∧ q₁b.IsPath ∧
      q₁a.length = a₁ ∧ q₁b.length = a₁ + 1 ∧
      (∀ z ∈ q₁a.support, z ∈ U₁ ∨ z = x₁ ∨ z = y₁) ∧
      (∀ z ∈ q₁b.support, z ∈ U₁ ∨ z = x₁ ∨ z = y₁))
    (hQ₂ : ∃ (q₂a q₂b : G.Walk x₂ y₂), q₂a.IsPath ∧ q₂b.IsPath ∧
      q₂a.length = a₂ ∧ q₂b.length = a₂ + 1 ∧
      (∀ z ∈ q₂a.support, z ∈ U₂ ∨ z = x₂ ∨ z = y₂) ∧
      (∀ z ∈ q₂b.support, z ∈ U₂ ∨ z = x₂ ∨ z = y₂))
    {p₁ : G.Walk x₁ x₂} {p₂ : G.Walk y₁ y₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ z ∈ p₁.support, z ∉ p₂.support) :
    (p₁.length + p₂.length + a₁ + a₂) % 4 = 1 := by
  obtain ⟨q₁a, q₁b, hq₁a, hq₁b, hl₁a, hl₁b, hs₁a, hs₁b⟩ := hQ₁
  obtain ⟨q₂a, q₂b, hq₂a, hq₂b, hl₂a, hl₂b, hs₂a, hs₂b⟩ := hQ₂
  have hmk : ∀ (q₁ : G.Walk x₁ y₁) (q₂ : G.Walk x₂ y₂), q₁.IsPath → q₂.IsPath →
      (∀ z ∈ q₁.support, z ∈ U₁ ∨ z = x₁ ∨ z = y₁) →
      (∀ z ∈ q₂.support, z ∈ U₂ ∨ z = x₂ ∨ z = y₂) →
      (2 ≤ p₁.length + p₂.length + q₂.length ∨ 2 ≤ q₁.length) →
      ∃ c : G.Walk x₁ x₁, c.IsCycle ∧ c.length = p₁.length + p₂.length + q₁.length + q₂.length :=
    fun _ _ hq₁ hq₂ hs₁ hs₂ hlen ↦
      exists_cycle_of_disjoint_paths_and_side_paths hx₁y₁ hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁
        hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂ hUdisj hsep₁ hsep₂ hp₁ hp₂ hdisj hq₁ hq₂ hs₁ hs₂ hlen
  have hnot2 : ¬ (4 ∣ p₁.length + p₂.length + a₁ + a₂ + 2) := fun hdvd ↦ by
    obtain ⟨c, hc, hcl⟩ := hmk q₁b q₂b hq₁b hq₂b hs₁b hs₂b (Or.inr (by omega))
    exact hcyc ⟨x₁, c, hc, by omega⟩
  have hnot1 : ¬ (4 ∣ p₁.length + p₂.length + a₁ + a₂ + 1) := fun hdvd ↦ by
    obtain ⟨c, hc, hcl⟩ := hmk q₁b q₂a hq₁b hq₂a hs₁b hs₂a (Or.inr (by omega))
    exact hcyc ⟨x₁, c, hc, by omega⟩
  have hnot0 : ¬ (4 ∣ p₁.length + p₂.length + a₁ + a₂) := fun hdvd ↦ by
    by_cases hbig : 2 ≤ p₁.length + p₂.length + a₂ ∨ 2 ≤ a₁
    · obtain ⟨c, hc, hcl⟩ := hmk q₁a q₂a hq₁a hq₂a hs₁a hs₂a (by omega)
      exact hcyc ⟨x₁, c, hc, by omega⟩
    · rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;> omega
  omega

/-- **Subclaim 6.1**: if $p_1, p_2$ are any two vertex-disjoint paths from
$\{x_1, y_1\}$ to $\{x_2, y_2\}$, then $|p_1| + |p_2| \equiv |P^x| + |P^y| \pmod 4$. -/
theorem clEquiv {G : SimpleGraph V} (hcyc : ¬ HasCycleDivFour G)
    {x₁ y₁ x₂ y₂ : V} {U₁ U₂ : Set V} (hx₁y₁ : x₁ ≠ y₁)
    (hx₁U₁ : x₁ ∉ U₁) (hx₂U₁ : x₂ ∉ U₁) (hy₁U₁ : y₁ ∉ U₁) (hy₂U₁ : y₂ ∉ U₁)
    (hx₁U₂ : x₁ ∉ U₂) (hx₂U₂ : x₂ ∉ U₂) (hy₁U₂ : y₁ ∉ U₂) (hy₂U₂ : y₂ ∉ U₂)
    (hUdisj : Disjoint U₁ U₂)
    (hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁)
    (hsep₂ : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ∈ U₂ ∨ v = x₂ ∨ v = y₂)
    (hT₁ : IsT1Construction G x₁ y₁ U₁ ∨ IsT2UpToSwitch G x₁ y₁ U₁)
    (hT₂ : IsT1Construction G x₂ y₂ U₂ ∨ IsT2UpToSwitch G x₂ y₂ U₂)
    {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂} (hPx : Px.IsPath) (hPy : Py.IsPath)
    (hPdisj : ∀ z ∈ Px.support, z ∉ Py.support)
    {b₁ b₂ : V} (hb : (b₁ = x₂ ∧ b₂ = y₂) ∨ (b₁ = y₂ ∧ b₂ = x₂))
    {p₁ : G.Walk x₁ b₁} {p₂ : G.Walk y₁ b₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hpdisj : ∀ z ∈ p₁.support, z ∉ p₂.support) :
    (p₁.length + p₂.length) % 4 = (Px.length + Py.length) % 4 := by
  have hex : ∀ {x y : V} {U : Set V},
      (IsT1Construction G x y U ∨ IsT2UpToSwitch G x y U) →
      ∃ a : ℕ, (a = 1 ∨ a = 3) ∧
        ∃ (qa qb : G.Walk x y), qa.IsPath ∧ qb.IsPath ∧ qa.length = a ∧ qb.length = a + 1 ∧
          (∀ z ∈ qa.support, z ∈ U ∨ z = x ∨ z = y) ∧
          (∀ z ∈ qb.support, z ∈ U ∨ z = x ∨ z = y) := fun hT ↦
    hT.elim (fun h1 ↦ ⟨1, Or.inl rfl, h1.exists_paths_len_one_two⟩)
      (fun h2 ↦ ⟨3, Or.inr rfl, h2.exists_paths_len_three_four⟩)
  obtain ⟨a₁, ha₁, hQ₁⟩ := hex hT₁
  obtain ⟨a₂, ha₂, hQ₂⟩ := hex hT₂
  have hPmod := clEquiv_mod_four hcyc hx₁y₁ hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
    hUdisj hsep₁ hsep₂ ha₁ ha₂ hQ₁ hQ₂ hPx hPy hPdisj
  rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · subst b₁; subst b₂
    have hpmod := clEquiv_mod_four hcyc hx₁y₁ hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
      hUdisj hsep₁ hsep₂ ha₁ ha₂ hQ₁ hQ₂ hp₁ hp₂ hpdisj
    omega
  · subst b₁; subst b₂
    obtain ⟨q₂a, q₂b, hq₂a, hq₂b, hl₂a, hl₂b, hs₂a, hs₂b⟩ := hQ₂
    have hQ₂' : ∃ (q₂a q₂b : G.Walk y₂ x₂), q₂a.IsPath ∧ q₂b.IsPath ∧
        q₂a.length = a₂ ∧ q₂b.length = a₂ + 1 ∧
        (∀ z ∈ q₂a.support, z ∈ U₂ ∨ z = y₂ ∨ z = x₂) ∧
        (∀ z ∈ q₂b.support, z ∈ U₂ ∨ z = y₂ ∨ z = x₂) :=
      ⟨q₂a.reverse, q₂b.reverse, hq₂a.reverse, hq₂b.reverse, by simpa using hl₂a,
        by simpa using hl₂b, fun z hz ↦ (hs₂a z (by simpa using hz)).imp_right Or.symm,
        fun z hz ↦ (hs₂b z (by simpa using hz)).imp_right Or.symm⟩
    have hpmod := clEquiv_mod_four hcyc hx₁y₁ hx₁U₁ hy₂U₁ hy₁U₁ hx₂U₁ hx₁U₂ hy₂U₂ hy₁U₂ hx₂U₂
      hUdisj hsep₁ (fun u hu v huv ↦ (hsep₂ u hu v huv).imp_right Or.symm)
      ha₁ ha₂ hQ₁ hQ₂' hp₁ hp₂ hpdisj
    omega

end SubclaimEquiv

/-! ### 3. Subclaim 6.2 -/

section SubclaimNoComponent
variable {V : Type*}

private lemma exists_even_path_through_comp {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {S : Set V} {v₀ : V} (hv₀ : v₀ ∉ S)
    (hS3 : ∃ w₁ w₂ w₃ : V, w₁ ∈ S ∧ w₂ ∈ S ∧ w₃ ∈ S ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃)
    (hSw : ∃ w₀ ∈ S, ∀ u ∈ compVerts G S ((G.induce Sᶜ).connectedComponentMk ⟨v₀, hv₀⟩),
      ¬ G.Adj u w₀) :
    let C := (G.induce Sᶜ).connectedComponentMk ⟨v₀, hv₀⟩
    let H := compVerts G S C
    ∃ (u₁ u₂ : V) (p : G.Walk u₁ u₂), u₁ ≠ u₂ ∧ u₁ ∈ S ∧ u₂ ∈ S ∧
      (∃ a ∈ H, G.Adj a u₁) ∧ (∃ b ∈ H, G.Adj b u₂) ∧
      p.IsPath ∧ Even p.length ∧ 2 ≤ p.length ∧
      ∀ z ∈ p.support, z = u₁ ∨ z = u₂ ∨ z ∈ H := by
  classical
  let C := (G.induce Sᶜ).connectedComponentMk ⟨v₀, hv₀⟩
  let H := compVerts G S C
  have hv₀H : v₀ ∈ H := ⟨hv₀, rfl⟩
  let N : Finset V := Finset.univ.filter fun w ↦ w ∈ S ∧ ∃ u ∈ H, G.Adj u w
  have h2 := clTwoConnected hG
  have hN2 : 2 ≤ N.card := by
    by_contra hlt
    have hle1 : N.card ≤ 1 := by omega
    obtain ⟨w₁, w₂, w₃, hw₁S, hw₂S, hw₃S, h12, h13, h23⟩ := hS3
    have hex_t : ∃ t ∈ S, t ∉ N := by
      by_cases h1 : w₁ ∉ N
      · exact ⟨w₁, hw₁S, h1⟩
      · by_cases h2' : w₂ ∉ N
        · exact ⟨w₂, hw₂S, h2'⟩
        · push Not at h1 h2'
          have : 2 ≤ N.card := Finset.one_lt_card.mpr ⟨w₁, h1, w₂, h2', h12⟩
          omega
    obtain ⟨t, htS, htN⟩ := hex_t
    have hv₀N : v₀ ∉ (N : Set V) := fun h ↦ hv₀ (Finset.mem_filter.mp h).2.1
    have hpre : (G.induce ((N : Set V)ᶜ)).Preconnected := (isVertexConnected_iff.mp h2).2
      (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (by omega : N.card < 2))
    obtain ⟨p_sub⟩ := hpre ⟨v₀, hv₀N⟩ ⟨t, htN⟩
    let p : G.Walk v₀ t := p_sub.map (⟨Subtype.val, fun h ↦ h⟩ : G.induce ((N : Set V)ᶜ) →g G)
    have hp_av : ∀ z ∈ p.support, z ∉ N := fun z hz ↦ by
      dsimp only [p] at hz; rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨⟨_, hz'⟩, _, rfl⟩ := hz; exact hz'
    obtain ⟨u, hu, huH, w, hw, hwH, huw⟩ := walk_exists_first_outside p hv₀H fun htH ↦ htH.1 htS
    rcases mem_compVerts_or_mem_of_adj huH huw with hw' | hwS
    · exact hwH hw'
    · exact hp_av w hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, u, huH, huw⟩)
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩ :
        ∃ a₁ ∈ N, ∃ a₂ ∈ N, ∃ a₃ ∈ N, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ := by
      obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
      obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem ha₁]; omega : 0 < (N.erase a₁).card)
      obtain ⟨a₃, ha₃⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem ha₂, Finset.card_erase_of_mem ha₁]; omega :
          0 < ((N.erase a₁).erase a₂).card)
      have ha₂' := Finset.mem_erase.mp ha₂
      have ha₃' := Finset.mem_erase.mp ha₃
      have ha₃'' := Finset.mem_erase.mp ha₃'.2
      exact ⟨a₁, ha₁, a₂, ha₂'.2, a₃, ha₃''.2, ha₂'.1.symm, ha₃''.1.symm, ha₃'.1.symm⟩
    have hnb : ∀ a ∈ N, a ∈ S ∧
        ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = C ∧ G.Adj w.1 a := fun a ha ↦ by
      obtain ⟨_, haS, u, ⟨huS, huC⟩, hua⟩ := Finset.mem_filter.mp ha
      exact ⟨haS, ⟨u, huS⟩, huC, hua⟩
    obtain ⟨ha₁S, hw₁⟩ := hnb a₁ ha₁
    obtain ⟨ha₂S, hw₂⟩ := hnb a₂ ha₂
    obtain ⟨ha₃S, hw₃⟩ := hnb a₃ ha₃
    obtain ⟨z, hzS, π₁, π₂, π₃, hzC, hπ₁, hπ₂, hπ₃, hne₁, hne₂, hne₃,
        hd₁, hd₂, hd₃, h12d, h13d, h23d⟩ :=
      exists_tripod_of_component C ha₁S ha₂S ha₃S h12 h13 h23 hw₁ hw₂ hw₃
    have hmk : ∀ {x y : V} (hxN : x ∈ N) (hyN : y ∈ N) (hxy : x ≠ y)
        (πx : G.Walk z x) (πy : G.Walk z y),
        πx.IsPath → πy.IsPath → πx.darts ≠ [] → πy.darts ≠ [] →
        (∀ w ∈ πx.support.dropLast, ∃ hw : w ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨w, hw⟩ = C) →
        (∀ w ∈ πy.support.dropLast, ∃ hw : w ∉ S, (G.induce Sᶜ).connectedComponentMk ⟨w, hw⟩ = C) →
        (∀ w ∈ πx.support.tail, w ∉ πy.support) →
        Even (πx.length + πy.length) →
        ∃ (u₁ u₂ : V) (p : G.Walk u₁ u₂), u₁ ≠ u₂ ∧ u₁ ∈ S ∧ u₂ ∈ S ∧
          (∃ a ∈ H, G.Adj a u₁) ∧ (∃ b ∈ H, G.Adj b u₂) ∧
          p.IsPath ∧ Even p.length ∧ 2 ≤ p.length ∧
          ∀ w ∈ p.support, w = u₁ ∨ w = u₂ ∨ w ∈ H := by
      intro x y hxN hyN hxy πx πy hπx hπy hnex hney hdx hdy hdisj heven
      have hlen_pos : ∀ {u : V} (π : G.Walk z u), π.darts ≠ [] → 1 ≤ π.length := fun π hne ↦ by
        cases π with | nil => exact (hne rfl).elim | cons _ _ => simp
      have hsub_H : ∀ {u : V} (π : G.Walk z u)
          (hd : ∀ w ∈ π.support.dropLast, ∃ hw : w ∉ S,
            (G.induce Sᶜ).connectedComponentMk ⟨w, hw⟩ = C),
          ∀ w ∈ π.support, w = u ∨ w ∈ H := fun {u} π hd w hw ↦ by
        have hsp : π.support = π.support.dropLast ++ [u] := by
          conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil π)]
          rw [Walk.getLast_support]
        rw [hsp, List.mem_append, List.mem_singleton] at hw
        exact hw.elim (fun h ↦ Or.inr (hd w h)) Or.inl
      refine ⟨x, y, πx.reverse.append πy, hxy, (Finset.mem_filter.mp hxN).2.1,
        (Finset.mem_filter.mp hyN).2.1, (Finset.mem_filter.mp hxN).2.2,
        (Finset.mem_filter.mp hyN).2.2, ?_, by simpa [Walk.length_append] using heven,
        by rw [Walk.length_append, Walk.length_reverse]; have := hlen_pos πx hnex
           have := hlen_pos πy hney; omega, fun w hw ↦ ?_⟩
      · refine isPath_append_of_support_inter hπx.reverse hπy fun w hwx hwy ↦ ?_
        rw [Walk.support_reverse, List.mem_reverse] at hwx
        have hcons : πx.support = z :: πx.support.tail := by cases πx <;> rfl
        rw [hcons, List.mem_cons] at hwx
        exact hwx.resolve_right fun htail ↦ hdisj w htail hwy
      · rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
        rcases hw with hwx | hwy
        · exact (hsub_H πx hdx w hwx).imp_right Or.inr
        · exact (hsub_H πy hdy w hwy).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
    have hpar : Even (π₁.length + π₂.length) ∨ Even (π₁.length + π₃.length) ∨
        Even (π₂.length + π₃.length) := by simp only [Nat.even_iff]; omega
    rcases hpar with h | h | h
    · exact hmk ha₁ ha₂ h12 π₁ π₂ hπ₁ hπ₂ hne₁ hne₂ hd₁ hd₂ h12d h
    · exact hmk ha₁ ha₃ h13 π₁ π₃ hπ₁ hπ₃ hne₁ hne₃ hd₁ hd₃ h13d h
    · exact hmk ha₂ ha₃ h23 π₂ π₃ hπ₂ hπ₃ hne₂ hne₃ hd₂ hd₃ h23d h
  · have hNeq : N.card = 2 := by omega
    obtain ⟨u₁, u₂, hu12, hNeq'⟩ := Finset.card_eq_two.mp hNeq
    have hu₁N : u₁ ∈ N := by rw [hNeq']; simp
    have hu₂N : u₂ ∈ N := by rw [hNeq']; simp
    have hsepH : ∀ u ∈ H, ∀ v, G.Adj u v → v ∈ H ∨ v = u₁ ∨ v = u₂ := fun u hu v huv ↦ by
      rcases mem_compVerts_or_mem_of_adj hu huv with hvH | hvS
      · exact Or.inl hvH
      · have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, u, hu, huv⟩
        rw [hNeq', Finset.mem_insert, Finset.mem_singleton] at hvN
        exact Or.inr hvN
    have hu₁S : u₁ ∈ S := (Finset.mem_filter.mp hu₁N).2.1
    have hu₂S : u₂ ∈ S := (Finset.mem_filter.mp hu₂N).2.1
    have hv₀_not12 : v₀ ∉ ({u₁, u₂} : Set V) := fun h ↦
      h.elim (fun h' ↦ hv₀ (h' ▸ hu₁S)) (fun h' ↦ hv₀ (h' ▸ hu₂S))
    let cH := (G.induce ({u₁, u₂}ᶜ : Set V)).connectedComponentMk ⟨v₀, hv₀_not12⟩
    have hcH_eq : compVerts G {u₁, u₂} cH = H := by
      ext x; constructor
      · rintro ⟨hx12, hxc⟩
        obtain ⟨w⟩ := ConnectedComponent.exact hxc.symm
        let ι12 : G.induce ({u₁, u₂}ᶜ : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
        let wG : G.Walk v₀ x := w.map ι12
        have hwG_av : ∀ z ∈ wG.support, z ≠ u₁ ∧ z ≠ u₂ := fun z hz ↦ by
          dsimp only [wG] at hz; rw [Walk.support_map, List.mem_map] at hz
          obtain ⟨⟨_, hz'⟩, _, rfl⟩ := hz
          exact ⟨fun h ↦ hz' (Or.inl h), fun h ↦ hz' (Or.inr h)⟩
        by_contra hxH
        obtain ⟨a, _, haH, b, hbw, hbH, hab⟩ := walk_exists_first_outside wG hv₀H hxH
        rcases hsepH a haH b hab with hb' | rfl | rfl
        · exact hbH hb'
        · exact (hwG_av b hbw).1 rfl
        · exact (hwG_av b hbw).2 rfl
      · intro hxH
        have hx12 : x ∉ ({u₁, u₂} : Set V) := fun h ↦
          h.elim (fun h' ↦ hxH.1 (h' ▸ hu₁S)) (fun h' ↦ hxH.1 (h' ▸ hu₂S))
        refine ⟨hx12, ?_⟩
        obtain ⟨w⟩ := (connected_induce_compVerts G S C).preconnected ⟨x, hxH⟩ ⟨v₀, hv₀H⟩
        let ιH : G.induce H →g G := ⟨Subtype.val, fun h ↦ h⟩
        have hw_av : ∀ z ∈ (w.map ιH).support, z ∉ ({u₁, u₂} : Set V) := by
          intro z hz
          rw [Walk.support_map, List.mem_map] at hz
          obtain ⟨⟨z', hzH⟩, _, rfl⟩ := hz
          rintro (h1 | h2)
          · change z' = u₁ at h1; exact hzH.1 (h1 ▸ hu₁S)
          · have h2' : z' = u₂ := Set.mem_singleton_iff.mp h2; exact hzH.1 (h2' ▸ hu₂S)
        exact ConnectedComponent.sound ⟨(w.map ιH).induce _ hw_av⟩
    obtain ⟨w₀, hw₀S, hw₀_nadj⟩ := hSw
    have hw₀_not12 : w₀ ∉ ({u₁, u₂} : Set V) := fun h ↦ by
      rcases h with rfl | rfl
      · obtain ⟨a, haH, hau⟩ := (Finset.mem_filter.mp hu₁N).2.2; exact hw₀_nadj a haH hau
      · obtain ⟨a, haH, hau⟩ := (Finset.mem_filter.mp hu₂N).2.2; exact hw₀_nadj a haH hau
    have hcut : IsTwoCut G u₁ u₂ := by
      refine ⟨hu12, fun hconn ↦ ?_⟩
      have hw₀_in : w₀ ∈ compVerts G {u₁, u₂} cH :=
        ⟨hw₀_not12, ConnectedComponent.sound (hconn.preconnected _ _)⟩
      rw [hcH_eq] at hw₀_in; exact hw₀_in.1 hw₀S
    obtain ⟨p, hp, heven, hlen2, hsupp⟩ := exists_evenPath_in_comp hG hcut cH
    refine ⟨u₁, u₂, p, hu12, hu₁S, hu₂S, (Finset.mem_filter.mp hu₁N).2.2,
      (Finset.mem_filter.mp hu₂N).2.2, hp, heven, hlen2, fun z hz ↦ ?_⟩
    rcases hsupp z hz with h | rfl | rfl
    · rw [hcH_eq] at h; exact Or.inr (Or.inr h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma exists_even_path_via_side {G : SimpleGraph V} {x y u v : V} {U : Set V}
    {px : G.Walk u x} {py : G.Walk y v} (hpx : px.IsPath) (hpy : py.IsPath)
    (hpxU : ∀ z ∈ px.support, z ∉ U) (hpyU : ∀ z ∈ py.support, z ∉ U)
    (hxy_disj : ∀ z ∈ px.support, z ∉ py.support)
    (hAdj : IsAdjustablePath G x y (U ∪ {x, y})) :
    ∃ p : G.Walk u v, p.IsPath ∧ Even p.length ∧
      ∀ z ∈ p.support, z ∈ U ∨ z ∈ px.support ∨ z ∈ py.support := by
  obtain ⟨qe, qo, hqe, hqo, he, ho, hqeS, hqoS⟩ := hAdj.exists_even_and_odd_path
  have hbuild : ∀ (q : G.Walk x y), q.IsPath → (∀ z ∈ q.support, z ∈ U ∪ {x, y}) →
      ((px.append q).append py).IsPath ∧
        ∀ z ∈ ((px.append q).append py).support, z ∈ U ∨ z ∈ px.support ∨ z ∈ py.support := by
    intro q hq hqS
    have hpq : (px.append q).IsPath := isPath_append_of_support_inter hpx hq fun z hzx hzq ↦ by
      rcases hqS z hzq with hU | hx | hy
      · exact (hpxU z hzx hU).elim
      · exact hx
      · exact (hxy_disj z hzx (Set.mem_singleton_iff.mp hy ▸ Walk.start_mem_support py)).elim
    refine ⟨isPath_append_of_support_inter hpq hpy fun z hzpq hzy ↦ ?_, fun z hz ↦ ?_⟩
    · rcases (Walk.mem_support_append_iff px q).mp hzpq with hzx | hzq
      · exact (hxy_disj z hzx hzy).elim
      · rcases hqS z hzq with hU | hx | hy
        · exact (hpyU z hzy hU).elim
        · exact (hxy_disj z (hx ▸ Walk.end_mem_support px) hzy).elim
        · exact Set.mem_singleton_iff.mp hy
    · simp only [Walk.mem_support_append_iff] at hz
      rcases hz with (hzx | hzq) | hzy
      · exact Or.inr (Or.inl hzx)
      · rcases hqS z hzq with hU | hx | hy
        · exact Or.inl hU
        · exact Or.inr (Or.inl (hx ▸ Walk.end_mem_support px))
        · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp hy ▸ Walk.start_mem_support py))
      · exact Or.inr (Or.inr hzy)
  rcases Nat.even_or_odd (px.length + py.length) with hp | hp
  · obtain ⟨hpath, hsupp⟩ := hbuild qe hqe hqeS
    refine ⟨(px.append qe).append py, hpath, ?_, hsupp⟩
    rw [Walk.length_append, Walk.length_append]
    rw [Nat.even_iff] at hp he ⊢; omega
  · obtain ⟨hpath, hsupp⟩ := hbuild qo hqo hqoS
    refine ⟨(px.append qo).append py, hpath, ?_, hsupp⟩
    rw [Walk.length_append, Walk.length_append]
    rw [Nat.odd_iff] at hp ho; rw [Nat.even_iff]; omega

private lemma no_even_same_path_chord {G : SimpleGraph V} (hcyc : ¬ HasCycleDivFour G)
    {x₁ y₁ x₂ y₂ : V} {U₁ U₂ : Set V} (hx₁y₁ : x₁ ≠ y₁)
    (hx₁U₁ : x₁ ∉ U₁) (hx₂U₁ : x₂ ∉ U₁) (hy₁U₁ : y₁ ∉ U₁) (hy₂U₁ : y₂ ∉ U₁)
    (hx₁U₂ : x₁ ∉ U₂) (hx₂U₂ : x₂ ∉ U₂) (hy₁U₂ : y₁ ∉ U₂) (hy₂U₂ : y₂ ∉ U₂)
    (hUdisj : Disjoint U₁ U₂)
    (hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁)
    (hsep₂ : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ∈ U₂ ∨ v = x₂ ∨ v = y₂)
    (hT₁ : IsT1Construction G x₁ y₁ U₁ ∨ IsT2UpToSwitch G x₁ y₁ U₁)
    (hT₂ : IsT1Construction G x₂ y₂ U₂ ∨ IsT2UpToSwitch G x₂ y₂ U₂)
    {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂} (hPx : Px.IsPath) (hPy : Py.IsPath)
    (hPdisj : ∀ z ∈ Px.support, z ∉ Py.support)
    {i j : ℕ} (hij : i < j) (hj : j ≤ Px.length)
    {p : G.Walk (Px.getVert i) (Px.getVert j)} (hp : p.IsPath) (heven : Even p.length)
    (hp2 : 2 ≤ p.length)
    (hp_av : ∀ z ∈ p.support, z = Px.getVert i ∨ z = Px.getVert j ∨
      (z ∉ Px.support ∧ z ∉ Py.support)) : False := by
  let pL := walkTake Px i
  let pM := walkSeg Px i j (Nat.le_of_lt hij)
  let pR := walkDrop Px j
  have hi : i ≤ Px.length := by omega
  have hpL : pL.IsPath := walkTake_isPath hPx i
  have hpM : pM.IsPath := walkSeg_isPath hPx (Nat.le_of_lt hij)
  have hpR : pR.IsPath := walkDrop_isPath hPx j
  have hpLp : (pL.append p).IsPath := isPath_append_of_support_inter hpL hp fun z hzL hzp ↦ by
    rcases hp_av z hzp with rfl | rfl | ⟨hnotPx, _⟩
    · rfl
    · rw [mem_support_walkTake_iff Px hi] at hzL
      obtain ⟨t, hti, htj⟩ := hzL
      have := (getVert_eq_iff_of_isPath hPx (by omega) hj).mp htj; omega
    · exact (hnotPx (walkTake_support_subset Px i hzL)).elim
  let p₁ : G.Walk x₁ x₂ := (pL.append p).append pR
  have hp₁ : p₁.IsPath := isPath_append_of_support_inter hpLp hpR fun z hzLp hzR ↦ by
    rw [mem_support_walkDrop_iff Px hj] at hzR
    obtain ⟨t, hjt, htl, rfl⟩ := hzR
    rcases (Walk.mem_support_append_iff pL p).mp hzLp with hzL | hzp
    · rw [mem_support_walkTake_iff Px hi] at hzL
      obtain ⟨s, hsi, hst⟩ := hzL
      have := (getVert_eq_iff_of_isPath hPx (by omega) htl).mp hst; omega
    · rcases hp_av _ hzp with h1 | h2 | ⟨hnotPx, _⟩
      · have := (getVert_eq_iff_of_isPath hPx htl hi).mp h1; omega
      · exact h2
      · exact (hnotPx (Walk.getVert_mem_support Px t)).elim
  have hp₁_disj : ∀ z ∈ p₁.support, z ∉ Py.support := fun z hz1 hz2 ↦ by
    simp only [p₁, Walk.mem_support_append_iff] at hz1
    rcases hz1 with (hzL | hzp) | hzR
    · exact hPdisj z (walkTake_support_subset Px i hzL) hz2
    · rcases hp_av z hzp with rfl | rfl | ⟨_, hnotPy⟩
      · exact hPdisj _ (Walk.getVert_mem_support Px i) hz2
      · exact hPdisj _ (Walk.getVert_mem_support Px j) hz2
      · exact hnotPy hz2
    · exact hPdisj z (walkDrop_support_subset Px j hzR) hz2
  have hmod := clEquiv hcyc hx₁y₁ hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
    hUdisj hsep₁ hsep₂ hT₁ hT₂ hPx hPy hPdisj (Or.inl ⟨rfl, rfl⟩) hp₁ hPy hp₁_disj
  have hlen1 : p₁.length = i + p.length + (Px.length - j) := by
    simp only [p₁, pL, pR, Walk.length_append, walkTake_length_of_le Px hi, walkDrop_length]
  have hlenM : pM.length = j - i := walkSeg_length Px (Nat.le_of_lt hij) hj
  have hdiv : 4 ∣ pM.length + p.length := by
    rw [Nat.even_iff] at heven; omega
  have hne_ij : Px.getVert i ≠ Px.getVert j := fun h ↦ by
    have := (getVert_eq_iff_of_isPath hPx hi hj).mp h; omega
  have hMp_disj : ∀ z ∈ pM.support, z ∈ p.support → z = Px.getVert i ∨ z = Px.getVert j :=
    fun z hzM hzp ↦ (hp_av z hzp).imp_right fun h ↦ h.resolve_right fun ⟨hnotPx, _⟩ ↦ by
      rw [mem_support_walkSeg_iff Px (Nat.le_of_lt hij) hj] at hzM
      obtain ⟨t, _, _, rfl⟩ := hzM; exact hnotPx (Walk.getVert_mem_support Px t)
  have hne_Mp : pM ≠ p :=
    (ne_of_two_le_length_of_internallyDisjoint hp hp2 (fun z h1 h2 ↦ hMp_disj z h2 h1)).symm
  exact hcyc ⟨Px.getVert i, pM.append p.reverse,
    isCycle_append_reverse_of_internallyDisjoint hne_ij hpM hp hne_Mp hMp_disj,
    by simpa [Walk.length_append, Walk.length_reverse] using hdiv⟩

/-- **Subclaim 6.2**: every vertex of $G$ belongs to
$U_1 \cup U_2 \cup V(P^x) \cup V(P^y)$. -/
theorem clNoComponent {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x₁ y₁ x₂ y₂ : V} {U₁ U₂ : Set V} (hx₁y₁ : x₁ ≠ y₁)
    (hx₁U₁ : x₁ ∉ U₁) (hx₂U₁ : x₂ ∉ U₁) (hy₁U₁ : y₁ ∉ U₁) (hy₂U₁ : y₂ ∉ U₁)
    (hx₁U₂ : x₁ ∉ U₂) (hx₂U₂ : x₂ ∉ U₂) (hy₁U₂ : y₁ ∉ U₂) (hy₂U₂ : y₂ ∉ U₂)
    (hUdisj : Disjoint U₁ U₂)
    (hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁)
    (hsep₂ : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ∈ U₂ ∨ v = x₂ ∨ v = y₂)
    (hT₁ : IsT1Construction G x₁ y₁ U₁ ∨ IsT2UpToSwitch G x₁ y₁ U₁)
    (hT₂ : IsT1Construction G x₂ y₂ U₂ ∨ IsT2UpToSwitch G x₂ y₂ U₂)
    {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂} (hPx : Px.IsPath) (hPy : Py.IsPath)
    (hPdisj : ∀ z ∈ Px.support, z ∉ Py.support) :
    ∀ v : V, v ∈ U₁ ∨ v ∈ U₂ ∨ v ∈ Px.support ∨ v ∈ Py.support := by
  intro v₀; by_contra hv₀_not
  let S : Set V := {v | v ∈ U₁ ∨ v ∈ U₂ ∨ v ∈ Px.support ∨ v ∈ Py.support}
  have hv₀S : v₀ ∉ S := hv₀_not
  have hU₁ne : U₁.Nonempty := by
    have hc : 0 < U₁.ncard := hT₁.elim (fun h ↦ by rw [h.card_eq_one]; decide)
      (fun h ↦ by rw [h.card_eq_four]; decide)
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨w₁, hw₁U₁⟩ := hU₁ne
  have hS3 : ∃ a b c : V, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    ⟨w₁, x₁, y₁, Or.inl hw₁U₁, Or.inr (Or.inr (Or.inl (Walk.start_mem_support Px))),
      Or.inr (Or.inr (Or.inr (Walk.start_mem_support Py))),
      fun h ↦ hx₁U₁ (h ▸ hw₁U₁), fun h ↦ hy₁U₁ (h ▸ hw₁U₁), hx₁y₁⟩
  let C := (G.induce Sᶜ).connectedComponentMk ⟨v₀, hv₀S⟩
  let H := compVerts G S C
  have hw₁_nadj : ∀ u ∈ H, ¬ G.Adj u w₁ := fun u hu huw ↦ by
    rcases hsep₁ w₁ hw₁U₁ u huw.symm with huU | rfl | rfl
    · exact hu.1 (Or.inl huU)
    · exact hu.1 (Or.inr (Or.inr (Or.inl (Walk.start_mem_support Px))))
    · exact hu.1 (Or.inr (Or.inr (Or.inr (Walk.start_mem_support Py))))
  obtain ⟨u₁, u₂, p, hu12, hu₁S, hu₂S, ⟨a, haH, hau₁⟩, ⟨b, hbH, hbu₂⟩,
      hp, heven, hp2, hpsupp⟩ :=
    exists_even_path_through_comp hG hv₀S hS3 ⟨w₁, Or.inl hw₁U₁, hw₁_nadj⟩
  have hmemP : ∀ {u : V}, u ∈ S → (∃ c ∈ H, G.Adj c u) → u ∈ Px.support ∨ u ∈ Py.support := by
    rintro u (huU₁ | huU₂ | hux | huy) ⟨c, hcH, hcu⟩
    · rcases hsep₁ u huU₁ c hcu.symm with hcU | rfl | rfl
      · exact (hcH.1 (Or.inl hcU)).elim
      · exact (hcH.1 (Or.inr (Or.inr (Or.inl (Walk.start_mem_support Px))))).elim
      · exact (hcH.1 (Or.inr (Or.inr (Or.inr (Walk.start_mem_support Py))))).elim
    · rcases hsep₂ u huU₂ c hcu.symm with hcU | rfl | rfl
      · exact (hcH.1 (Or.inr (Or.inl hcU))).elim
      · exact (hcH.1 (Or.inr (Or.inr (Or.inl (Walk.end_mem_support Px))))).elim
      · exact (hcH.1 (Or.inr (Or.inr (Or.inr (Walk.end_mem_support Py))))).elim
    · exact Or.inl hux
    · exact Or.inr huy
  have hp_not_S : ∀ z ∈ p.support, z = u₁ ∨ z = u₂ ∨ z ∉ S := fun z hz ↦
    (hpsupp z hz).imp_right (Or.imp_right fun hzH ↦ hzH.1)
  have hp_av_P : ∀ z ∈ p.support, z = u₁ ∨ z = u₂ ∨ (z ∉ Px.support ∧ z ∉ Py.support) :=
    fun z hz ↦ (hp_not_S z hz).imp_right (Or.imp_right fun hzS ↦
      ⟨fun h ↦ hzS (Or.inr (Or.inr (Or.inl h))), fun h ↦ hzS (Or.inr (Or.inr (Or.inr h)))⟩)
  have hcross : ∀ {u v : V} (hu : u ∈ Px.support) (hv : v ∈ Py.support) (q : G.Walk u v),
      q.IsPath → Even q.length → (∀ z ∈ q.support, z = u ∨ z = v ∨ z ∉ S) → False := by
    intro u v hu hv q hq hqe hqS
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hp₁U₁ : ∀ z ∈ Px.support, z ∉ U₁ :=
      disjoint_path_notMem_sep hx₁U₁ hx₂U₁ hsep₁ hPx hPdisj
    have hp₂U₁ : ∀ z ∈ Py.support, z ∉ U₁ :=
      disjoint_path_notMem_sep hy₁U₁ hy₂U₁ (fun u hu v huv ↦ (hsep₁ u hu v huv).imp_right Or.symm)
        hPy (fun z h2 h1 ↦ hPdisj z h1 h2)
    have hp₁U₂ : ∀ z ∈ Px.support, z ∉ U₂ := fun z hz ↦
      disjoint_path_notMem_sep (p₂ := Py.reverse) hx₂U₂ hx₁U₂ hsep₂ hPx.reverse
        (fun w h1 h2 ↦ hPdisj w (by simpa using h1) (by simpa using h2)) z (by simpa using hz)
    have hp₂U₂ : ∀ z ∈ Py.support, z ∉ U₂ := fun z hz ↦
      disjoint_path_notMem_sep (p₂ := Px.reverse) hy₂U₂ hy₁U₂
        (fun u hu v huv ↦ (hsep₂ u hu v huv).imp_right Or.symm)
        hPy.reverse (fun w h2 h1 ↦ hPdisj w (by simpa using h1) (by simpa using h2))
        z (by simpa using hz)
    have hAdj₁ : IsAdjustablePath G x₁ y₁ (U₁ ∪ {x₁, y₁}) :=
      hT₁.elim IsT1Construction.isAdjustablePath IsT2UpToSwitch.isAdjustablePath
    have hAdj₂ : IsAdjustablePath G x₂ y₂ (U₂ ∪ {x₂, y₂}) :=
      hT₂.elim IsT1Construction.isAdjustablePath IsT2UpToSwitch.isAdjustablePath
    obtain ⟨q₁, hq₁, hq₁e, hq₁S⟩ := exists_even_path_via_side
      (walkTake_isPath hPx i).reverse (walkTake_isPath hPy j)
      (fun z hz ↦ hp₁U₁ z (walkTake_support_subset Px i (by simpa using hz)))
      (fun z hz ↦ hp₂U₁ z (walkTake_support_subset Py j hz))
      (fun z h1 h2 ↦ hPdisj z (walkTake_support_subset Px i (by simpa using h1))
        (walkTake_support_subset Py j h2)) hAdj₁
    obtain ⟨q₂, hq₂, hq₂e, hq₂S⟩ := exists_even_path_via_side
      (walkDrop_isPath hPx i) (walkDrop_isPath hPy j).reverse
      (fun z hz ↦ hp₁U₂ z (walkDrop_support_subset Px i hz))
      (fun z hz ↦ hp₂U₂ z (walkDrop_support_subset Py j (by simpa using hz)))
      (fun z h1 h2 ↦ hPdisj z (walkDrop_support_subset Px i h1)
        (walkDrop_support_subset Py j (by simpa using h2))) hAdj₂
    have hq₁_in_S : ∀ z ∈ q₁.support, z ∈ S := fun z hz ↦ by
      rcases hq₁S z hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (walkTake_support_subset Px i (by simpa using h))))
      · exact Or.inr (Or.inr (Or.inr (walkTake_support_subset Py j h)))
    have hq₂_in_S : ∀ z ∈ q₂.support, z ∈ S := fun z hz ↦ by
      rcases hq₂S z hz with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (walkDrop_support_subset Px i h)))
      · exact Or.inr (Or.inr (Or.inr (walkDrop_support_subset Py j (by simpa using h))))
    have hd_q_1 : ∀ z ∈ q.support, z ∈ q₁.support → z = Px.getVert i ∨ z = Py.getVert j :=
      fun z hz hz1 ↦ (hqS z hz).imp_right fun h ↦
        h.resolve_right fun hnotS ↦ hnotS (hq₁_in_S z hz1)
    have hd_q_2 : ∀ z ∈ q.support, z ∈ q₂.support → z = Px.getVert i ∨ z = Py.getVert j :=
      fun z hz hz2 ↦ (hqS z hz).imp_right fun h ↦
        h.resolve_right fun hnotS ↦ hnotS (hq₂_in_S z hz2)
    have hd_1_2 : ∀ z ∈ q₁.support, z ∈ q₂.support → z = Px.getVert i ∨ z = Py.getVert j := by
      intro z hz1 hz2
      rcases hq₁S z hz1 with hU1 | hPx1 | hPy1 <;> rcases hq₂S z hz2 with hU2 | hPx2 | hPy2
      · exact (Set.disjoint_left.mp hUdisj hU1 hU2).elim
      · exact (hp₁U₁ z (walkDrop_support_subset Px i hPx2) hU1).elim
      · exact (hp₂U₁ z (walkDrop_support_subset Py j (by simpa using hPy2)) hU1).elim
      · exact (hp₁U₂ z (walkTake_support_subset Px i (by simpa using hPx1)) hU2).elim
      · rw [Walk.support_reverse, List.mem_reverse, mem_support_walkTake_iff Px hi] at hPx1
        rw [mem_support_walkDrop_iff Px hi] at hPx2
        obtain ⟨s, hsi, rfl⟩ := hPx1; obtain ⟨t, hit, htl, hst⟩ := hPx2
        have hst' := (getVert_eq_iff_of_isPath hPx htl (by omega)).mp hst
        exact Or.inl (by congr 1; omega)
      · exact (hPdisj z (walkTake_support_subset Px i (by simpa using hPx1))
          (walkDrop_support_subset Py j (by simpa using hPy2))).elim
      · exact (hp₂U₂ z (walkTake_support_subset Py j hPy1) hU2).elim
      · exact (hPdisj z (walkDrop_support_subset Px i hPx2)
          (walkTake_support_subset Py j hPy1)).elim
      · rw [mem_support_walkTake_iff Py hj] at hPy1
        rw [Walk.support_reverse, List.mem_reverse, mem_support_walkDrop_iff Py hj] at hPy2
        obtain ⟨s, hsj, rfl⟩ := hPy1; obtain ⟨t, hjt, htl, hst⟩ := hPy2
        have hst' := (getVert_eq_iff_of_isPath hPy htl (by omega)).mp hst
        exact Or.inr (by congr 1; omega)
    exact hG.2.1 (hasCycleDivFour_of_thetaEven
      (fun (h : Px.getVert i = Py.getVert j) ↦
        hPdisj _ (Walk.getVert_mem_support Px i) (h ▸ Walk.getVert_mem_support Py j))
      hq hq₁ hq₂ hqe hq₁e hq₂e hd_q_1 hd_1_2 hd_q_2)
  rcases hmemP hu₁S ⟨a, haH, hau₁⟩ with hu₁x | hu₁y <;>
    rcases hmemP hu₂S ⟨b, hbH, hbu₂⟩ with hu₂x | hu₂y
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu₁x
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hu₂x
    have hij_ne : i ≠ j := fun h ↦ hu12 (by rw [h])
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact no_even_same_path_chord hG.2.1 hx₁y₁ hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
        hUdisj hsep₁ hsep₂ hT₁ hT₂ hPx hPy hPdisj hij hj hp heven hp2 hp_av_P
    · exact no_even_same_path_chord hG.2.1 hx₁y₁ hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
        hUdisj hsep₁ hsep₂ hT₁ hT₂ hPx hPy hPdisj hji hi hp.reverse (by simpa using heven)
        (by simpa using hp2) fun z hz ↦ by
          rcases hp_av_P z (by simpa using hz) with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
  · exact hcross hu₁x hu₂y p hp heven hp_not_S
  · exact hcross hu₂x hu₁y p.reverse hp.reverse (by simpa using heven) fun z hz ↦ by
      rcases hp_not_S z (by simpa using hz) with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu₁y
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hu₂y
    have hij_ne : i ≠ j := fun h ↦ hu12 (by rw [h])
    have hT₁' : IsT1Construction G y₁ x₁ U₁ ∨ IsT2UpToSwitch G y₁ x₁ U₁ :=
      hT₁.imp IsT1Construction.symm.mp IsT2UpToSwitch.symm.mp
    have hT₂' : IsT1Construction G y₂ x₂ U₂ ∨ IsT2UpToSwitch G y₂ x₂ U₂ :=
      hT₂.imp IsT1Construction.symm.mp IsT2UpToSwitch.symm.mp
    have hPdisj' : ∀ z ∈ Py.support, z ∉ Px.support := fun z h2 h1 ↦ hPdisj z h1 h2
    have hsep₁' := fun u hu v huv ↦ (hsep₁ u hu v huv).imp_right Or.symm
    have hsep₂' := fun u hu v huv ↦ (hsep₂ u hu v huv).imp_right Or.symm
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact no_even_same_path_chord hG.2.1 hx₁y₁.symm hy₁U₁ hy₂U₁ hx₁U₁ hx₂U₁
        hy₁U₂ hy₂U₂ hx₁U₂ hx₂U₂ hUdisj hsep₁' hsep₂' hT₁' hT₂' hPy hPx hPdisj' hij hj
        hp heven hp2 fun z hz ↦ (hp_av_P z hz).imp_right (Or.imp_right And.symm)
    · exact no_even_same_path_chord hG.2.1 hx₁y₁.symm hy₁U₁ hy₂U₁ hx₁U₁ hx₂U₁
        hy₁U₂ hy₂U₂ hx₁U₂ hx₂U₂ hUdisj hsep₁' hsep₂' hT₁' hT₂' hPy hPx hPdisj' hji hi
        hp.reverse (by simpa using heven) (by simpa using hp2) fun z hz ↦ by
          rcases hp_av_P z (by simpa using hz) with h | h | ⟨hx, hy⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨hy, hx⟩)

end SubclaimNoComponent

/-! ### 4. Minimality: Induced Paths and Non-Crossing Edges -/

section MinimalityConsequences
variable {V : Type*}

/-- Minimality of $|P^x| + |P^y|$ implies that $P^x$ is an induced (chordless) path: any edge
between $P^x[i]$ and $P^x[j]$ with $i < j$ satisfies $j = i + 1$. -/
theorem adj_getVert_eq_succ_of_min_paths {G : SimpleGraph V}
    {x₁ y₁ x₂ y₂ : V} {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂}
    (hPx : Px.IsPath) (hPy : Py.IsPath) (hPdisj : ∀ z ∈ Px.support, z ∉ Py.support)
    (hmin : ∀ {b₁ b₂ : V}, ((b₁ = x₂ ∧ b₂ = y₂) ∨ (b₁ = y₂ ∧ b₂ = x₂)) →
      ∀ (p₁ : G.Walk x₁ b₁) (p₂ : G.Walk y₁ b₂), p₁.IsPath → p₂.IsPath →
        (∀ z ∈ p₁.support, z ∉ p₂.support) → Px.length + Py.length ≤ p₁.length + p₂.length)
    {i j : ℕ} (hij : i < j) (hj : j ≤ Px.length) (hadj : G.Adj (Px.getVert i) (Px.getVert j)) :
    j = i + 1 := by
  by_contra hne
  have hlt : i + 1 < j := by omega
  have hi : i ≤ Px.length := by omega
  let pL := walkTake Px i
  let pR := walkDrop Px j
  let e : G.Walk (Px.getVert i) (Px.getVert j) := Walk.cons hadj Walk.nil
  have he : e.IsPath := Walk.IsPath.mk' (by simp [e, hadj.ne])
  have hpLe : (pL.append e).IsPath := isPath_append_of_support_inter (walkTake_isPath hPx i) he
    fun z hzL hze ↦ by
      simp only [e, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hze
      rcases hze with rfl | rfl
      · rfl
      · rw [mem_support_walkTake_iff Px hi] at hzL
        obtain ⟨t, hti, htj⟩ := hzL
        have := (getVert_eq_iff_of_isPath hPx (by omega) hj).mp htj; omega
  let p₁ : G.Walk x₁ x₂ := (pL.append e).append pR
  have hp₁ : p₁.IsPath := isPath_append_of_support_inter hpLe (walkDrop_isPath hPx j)
    fun z hzLe hzR ↦ by
      rw [mem_support_walkDrop_iff Px hj] at hzR
      obtain ⟨t, hjt, htl, rfl⟩ := hzR
      rcases (Walk.mem_support_append_iff pL e).mp hzLe with hzL | hze
      · rw [mem_support_walkTake_iff Px hi] at hzL
        obtain ⟨s, hsi, hst⟩ := hzL
        have := (getVert_eq_iff_of_isPath hPx (by omega) htl).mp hst; omega
      · simp only [e, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hze
        rcases hze with h1 | h2
        · have := (getVert_eq_iff_of_isPath hPx htl hi).mp h1; omega
        · exact h2
  have hp₁_sub : ∀ z ∈ p₁.support, z ∈ Px.support := fun z hz ↦ by
    simp only [p₁, Walk.mem_support_append_iff] at hz
    rcases hz with (hzL | hze) | hzR
    · exact walkTake_support_subset Px i hzL
    · simp only [e, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hze
      rcases hze with rfl | rfl <;> exact Walk.getVert_mem_support Px _
    · exact walkDrop_support_subset Px j hzR
  have hle := hmin (Or.inl ⟨rfl, rfl⟩) p₁ Py hp₁ hPy fun z hz1 hz2 ↦ hPdisj z (hp₁_sub z hz1) hz2
  have hlen1 : p₁.length = i + 1 + (Px.length - j) := by
    simp [p₁, pL, pR, e, Walk.length_append, walkTake_length_of_le Px hi, walkDrop_length]
  omega

/-- First step of Subclaim 6.3 (`main.tex` line 540): in a $(0 \bmod 4)$-cycle-free graph, no two
edges between minimum-length vertex-disjoint paths $P^x$ and $P^y$ are crossed. -/
theorem not_crossed_of_min_paths {G : SimpleGraph V} (hcyc : ¬ HasCycleDivFour G)
    {x₁ y₁ x₂ y₂ : V} {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂}
    (hPx : Px.IsPath) (hPy : Py.IsPath) (hPdisj : ∀ z ∈ Px.support, z ∉ Py.support)
    (hmin : ∀ {b₁ b₂ : V}, ((b₁ = x₂ ∧ b₂ = y₂) ∨ (b₁ = y₂ ∧ b₂ = x₂)) →
      ∀ (p₁ : G.Walk x₁ b₁) (p₂ : G.Walk y₁ b₂), p₁.IsPath → p₂.IsPath →
        (∀ z ∈ p₁.support, z ∉ p₂.support) → Px.length + Py.length ≤ p₁.length + p₂.length)
    {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ < i₂) (hi₂ : i₂ ≤ Px.length)
    (hj : j₂ < j₁) (hj₁ : j₁ ≤ Py.length)
    (h₁ : G.Adj (Px.getVert i₁) (Py.getVert j₁))
    (h₂ : G.Adj (Px.getVert i₂) (Py.getVert j₂)) : False := by
  have hi₁ : i₁ ≤ Px.length := by omega
  have hj₂ : j₂ ≤ Py.length := by omega
  by_cases hshort : i₂ = i₁ + 1 ∧ j₁ = j₂ + 1
  · obtain ⟨rfl, rfl⟩ := hshort
    have hpx_adj : G.Adj (Px.getVert i₁) (Px.getVert (i₁ + 1)) :=
      Px.adj_getVert_succ (by omega)
    have hpy_adj : G.Adj (Py.getVert j₂) (Py.getVert (j₂ + 1)) :=
      Py.adj_getVert_succ (by omega)
    have hne_x : Px.getVert i₁ ≠ Px.getVert (i₁ + 1) := hpx_adj.ne
    have hne_y : Py.getVert j₂ ≠ Py.getVert (j₂ + 1) := hpy_adj.ne
    have hne_xy : ∀ a b, Px.getVert a ≠ Py.getVert b := fun a b h ↦
      hPdisj _ (Walk.getVert_mem_support Px a) (h ▸ Walk.getVert_mem_support Py b)
    let c : G.Walk (Px.getVert i₁) (Px.getVert i₁) :=
      Walk.cons hpx_adj (Walk.cons h₂ (Walk.cons hpy_adj (Walk.cons h₁.symm Walk.nil)))
    have hc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨Walk.IsPath.mk' ?_, ?_⟩
      · simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hne_xy _ _, hne_xy _ _, hne_x.symm⟩, ⟨hne_y, (hne_xy _ _).symm⟩, (hne_xy _ _).symm⟩
      · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or, Sym2.eq_iff]
        exact ⟨⟨fun h ↦ hne_x h.1, fun h ↦ hne_xy _ _ h.1⟩,
          ⟨fun h ↦ hne_xy _ _ h.1, fun h ↦ hne_xy _ _ h.1⟩,
          ⟨fun h ↦ hne_xy _ _ h.1, fun h ↦ hne_xy _ _ h.2⟩⟩
    exact hcyc ⟨Px.getVert i₁, c, hc, by simp [c]⟩
  · have hsum3 : 3 ≤ (i₂ - i₁) + (j₁ - j₂) := by omega
    let e₁ : G.Walk (Px.getVert i₁) (Py.getVert j₁) := Walk.cons h₁ Walk.nil
    let e₂ : G.Walk (Py.getVert j₂) (Px.getVert i₂) := Walk.cons h₂.symm Walk.nil
    let p₁ : G.Walk x₁ y₂ := ((walkTake Px i₁).append e₁).append (walkDrop Py j₁)
    let p₂ : G.Walk y₁ x₂ := ((walkTake Py j₂).append e₂).append (walkDrop Px i₂)
    have hp₁e : ((walkTake Px i₁).append e₁).IsPath :=
      isPath_append_of_support_inter (walkTake_isPath hPx i₁)
        (Walk.IsPath.mk' (by simp [e₁, h₁.ne])) fun z hzL hze ↦ by
          simp only [e₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hze
          exact hze.elim id fun h ↦ (hPdisj z (walkTake_support_subset Px i₁ hzL)
            (h ▸ Walk.getVert_mem_support Py j₁)).elim
    have hp₁ : p₁.IsPath := isPath_append_of_support_inter hp₁e (walkDrop_isPath hPy j₁)
      fun z hz1 hzR ↦ by
        rcases (Walk.mem_support_append_iff _ e₁).mp hz1 with hzL | hze
        · exact (hPdisj z (walkTake_support_subset Px i₁ hzL)
            (walkDrop_support_subset Py j₁ hzR)).elim
        · simp only [e₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hze
          exact hze.elim (fun h ↦ (hPdisj z (h ▸ Walk.getVert_mem_support Px i₁)
            (walkDrop_support_subset Py j₁ hzR)).elim) id
    have hp₂e : ((walkTake Py j₂).append e₂).IsPath :=
      isPath_append_of_support_inter (walkTake_isPath hPy j₂)
        (Walk.IsPath.mk' (by simp [e₂, h₂.ne.symm])) fun z hzL hze ↦ by
          simp only [e₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hze
          exact hze.elim id fun h ↦ (hPdisj z (h ▸ Walk.getVert_mem_support Px i₂)
            (walkTake_support_subset Py j₂ hzL)).elim
    have hp₂ : p₂.IsPath := isPath_append_of_support_inter hp₂e (walkDrop_isPath hPx i₂)
      fun z hz2 hzR ↦ by
        rcases (Walk.mem_support_append_iff _ e₂).mp hz2 with hzL | hze
        · exact (hPdisj z (walkDrop_support_subset Px i₂ hzR)
            (walkTake_support_subset Py j₂ hzL)).elim
        · simp only [e₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hze
          exact hze.elim (fun h ↦ (hPdisj z (walkDrop_support_subset Px i₂ hzR)
            (h ▸ Walk.getVert_mem_support Py j₂)).elim) id
    have hp₁_mem : ∀ z ∈ p₁.support,
        (∃ s ≤ i₁, Px.getVert s = z) ∨ (∃ t, j₁ ≤ t ∧ t ≤ Py.length ∧ Py.getVert t = z) := by
      intro z hz; simp only [p₁, Walk.mem_support_append_iff] at hz
      rcases hz with (hzL | hze) | hzR
      · exact Or.inl ((mem_support_walkTake_iff Px hi₁).mp hzL)
      · simp only [e₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hze
        exact hze.elim (fun h ↦ Or.inl ⟨i₁, le_rfl, h.symm⟩)
          (fun h ↦ Or.inr ⟨j₁, le_rfl, hj₁, h.symm⟩)
      · exact Or.inr ((mem_support_walkDrop_iff Py hj₁).mp hzR)
    have hp₂_mem : ∀ z ∈ p₂.support,
        (∃ t ≤ j₂, Py.getVert t = z) ∨ (∃ s, i₂ ≤ s ∧ s ≤ Px.length ∧ Px.getVert s = z) := by
      intro z hz; simp only [p₂, Walk.mem_support_append_iff] at hz
      rcases hz with (hzL | hze) | hzR
      · exact Or.inl ((mem_support_walkTake_iff Py hj₂).mp hzL)
      · simp only [e₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hze
        exact hze.elim (fun h ↦ Or.inl ⟨j₂, le_rfl, h.symm⟩)
          (fun h ↦ Or.inr ⟨i₂, le_rfl, hi₂, h.symm⟩)
      · exact Or.inr ((mem_support_walkDrop_iff Px hi₂).mp hzR)
    have hp_disj : ∀ z ∈ p₁.support, z ∉ p₂.support := fun z hz1 hz2 ↦ by
      rcases hp₁_mem z hz1 with ⟨s, hs, rfl⟩ | ⟨t, ht1, htl, rfl⟩ <;>
        rcases hp₂_mem _ hz2 with ⟨u, hu, heq⟩ | ⟨u, hu1, hul, heq⟩
      · exact hPdisj _ (Walk.getVert_mem_support Px s) (heq ▸ Walk.getVert_mem_support Py u)
      · have := (getVert_eq_iff_of_isPath hPx hul (by omega)).mp heq; omega
      · have := (getVert_eq_iff_of_isPath hPy (by omega) htl).mp heq; omega
      · exact hPdisj _ (Walk.getVert_mem_support Px u) (heq.symm ▸ Walk.getVert_mem_support Py t)
    have hle := hmin (Or.inr ⟨rfl, rfl⟩) p₁ p₂ hp₁ hp₂ hp_disj
    have hl1 : p₁.length = i₁ + 1 + (Py.length - j₁) := by
      simp [p₁, e₁, Walk.length_append, walkTake_length_of_le Px hi₁, walkDrop_length]
    have hl2 : p₂.length = j₂ + 1 + (Px.length - i₂) := by
      simp [p₂, e₂, Walk.length_append, walkTake_length_of_le Py hj₂, walkDrop_length]
    omega

end MinimalityConsequences

end Papers.arxiv_2312_09999
