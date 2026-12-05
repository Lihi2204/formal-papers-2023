module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keira Behal, Tien Chih, "Fundamental Groups
   of Hamming Graphs", arXiv:2308.02938 (v3), https://arxiv.org/abs/2308.02938. Original paper
   copyright (c) 2023–2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.TimesHomotopy
public import Papers.arxiv_2308_02938.Basic

import Mathlib.Tactic.FinCases

/-!
# Pleats and Trivial Fundamental Groups of Binary Hamming Graphs $H(d, 2)$

This module formalizes Section 3 of Behal–Chih (`arXiv:2308.02938v3`): the characterization of
which uniform Hamming graphs $H(d, q)$ are pleats (stiff graphs), dimension reduction for closed
walks in binary Hamming graphs $H(d, 2)$, nullhomotopy of every closed walk in $H(d, 2)$, and
triviality of the $\times$-homotopy fundamental group $\Pi(H(d, 2), \mathbf{0})$.

## Main declarations

- `Papers.arxiv_2308_02938.not_isPleat_uniformHammingGraph_two_two`: $H(2, 2)$ is not a pleat.
- `Papers.arxiv_2308_02938.isPleat_uniformHammingGraph_iff`: $H(d, q)$ is a pleat if and only if
  $(d, q) \ne (2, 2)$.
- `Papers.arxiv_2308_02938.pleat_witness_uniformHammingGraph_three_two`,
  `Papers.arxiv_2308_02938.pleat_witness_uniformHammingGraph_two_three`: worked pleat-witness
  examples in $H(3, 2)$ and $H(2, 3)$.
- `Papers.arxiv_2308_02938.embedBinaryInit`, `Papers.arxiv_2308_02938.embedBinaryInit_origin`,
  `Papers.arxiv_2308_02938.binaryHamming_dimensionReduction`: every closed walk at the origin in
  $H(d + 1, 2)$ is $\times$-homotopic to a walk in the zero-last-coordinate subgraph $H(d, 2)$.
- `Papers.arxiv_2308_02938.spiderStep_binaryHamming_three_example`: concrete $H(3, 2)$
  spider-move reduction example.
- `Papers.arxiv_2308_02938.binaryHamming_closedWalk_xHomotopic_nil`: every closed walk at the
  origin in $H(d, 2)$ is $\times$-homotopic to the trivial walk.
- `Papers.arxiv_2308_02938.subsingleton_timesFundamentalGroup_binaryHamming`,
  `Papers.arxiv_2308_02938.timesFundamentalGroupBinaryHammingMulEquiv`:
  $\Pi(H(d, 2), \mathbf{0}) \cong \{1\}$.

## Source correspondence

Formalized from `Template.tex` (`arXiv:2308.02938v3`, Section 3):
- Example (`Template.tex:513-545`): `not_isPleat_uniformHammingGraph_two_two`.
- Lemma (`Template.tex:547-650`) and embedded examples (`Template.tex:551-603`,
  `Template.tex:605-647`): `isPleat_uniformHammingGraph_iff`,
  `pleat_witness_uniformHammingGraph_three_two`, `pleat_witness_uniformHammingGraph_two_three`.
- Lemma: `embedBinaryInit`, `embedBinaryInit_origin`,
  `binaryHamming_dimensionReduction`.
- Worked example (`Template.tex:680-760`): `spiderStep_binaryHamming_three_example`.
- Theorem: `binaryHamming_closedWalk_xHomotopic_nil`.
- Corollary: `subsingleton_timesFundamentalGroup_binaryHamming`,
  `timesFundamentalGroupBinaryHammingMulEquiv`.
-/

public section

namespace Papers.arxiv_2308_02938

open SimpleGraph

/-! ### 1. Pleat Characterization of $H(d, q)$ -/

section Pleat

private theorem not_adj_of_two_diff {d q : ℕ} {x y : Fin d → Fin q} {i j : Fin d}
    (hij : i ≠ j) (hi : x i ≠ y i) (hj : x j ≠ y j) :
    ¬ (uniformHammingGraph d q).Adj x y := by
  intro h
  have h1 : diffCoord h = i := diffCoord_eq_of_ne h hi
  have h2 : diffCoord h = j := diffCoord_eq_of_ne h hj
  exact hij (h1.symm.trans h2)

/-- The binary $2$-dimensional Hamming graph $H(2, 2)$ is not a pleat: the distinct vertices
$(0, 0)$ and $(1, 1)$ share the identical neighborhood $\{(0, 1), (1, 0)\}$. -/
theorem not_isPleat_uniformHammingGraph_two_two : ¬ (uniformHammingGraph 2 2).IsPleat := by
  rw [isPleat_iff]
  push Not
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0, fun w hw ↦ ?_⟩
  obtain ⟨i, hne, heq⟩ := uniformHammingGraph_adj.mp hw
  let j : Fin 2 := 1 - i
  have hji : j ≠ i := by fin_cases i <;> decide
  have hwj : w j = 0 := (heq j hji).symm
  have hwi : w i = 1 := by
    have h0 : (0 : Fin 2) ≠ w i := hne
    generalize w i = a at h0
    fin_cases a
    · exact (h0 rfl).elim
    · rfl
  rw [uniformHammingGraph_adj]
  refine ⟨j, by simp [hwj], fun k hk ↦ ?_⟩
  have hki : k = i := by
    revert hk
    change k ≠ 1 - i → k = i
    fin_cases i <;> fin_cases k <;> decide
  subst hki
  exact hwi.symm

private theorem isPleat_uniformHammingGraph_of_three_le_dim {d q : ℕ}
    (hd : 3 ≤ d) (hq : 2 ≤ q) : (uniformHammingGraph d q).IsPleat := by
  rw [isPleat_iff]
  intro u v huv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
  by_cases hshare : ∃ k : Fin d, u k = v k
  · obtain ⟨k, hk⟩ := hshare
    have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
    have hex : ∃ b : Fin q, b ≠ u k := by
      have hcard : ({u k} : Finset (Fin q)).card < Fintype.card (Fin q) := by
        rw [Finset.card_singleton, Fintype.card_fin]; omega
      obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨b, by simpa using hb⟩
    obtain ⟨b, hb⟩ := hex
    refine ⟨Function.update u k b, adj_uniformHammingGraph_update u k hb, ?_⟩
    refine not_adj_of_two_diff hkj ?_ ?_
    · simpa [hk] using hb.symm
    · simp [hkj.symm, hj.symm]
  · push Not at hshare
    let j₀ : Fin d := ⟨0, by omega⟩
    let k₁ : Fin d := ⟨1, by omega⟩
    let k₂ : Fin d := ⟨2, by omega⟩
    have hk₁_ne : k₁ ≠ j₀ := by simp [k₁, j₀, Fin.ext_iff]
    have hk₂_ne : k₂ ≠ j₀ := by simp [k₂, j₀, Fin.ext_iff]
    have hk₁₂ : k₁ ≠ k₂ := by simp [k₁, k₂, Fin.ext_iff]
    refine ⟨Function.update u j₀ (v j₀),
      adj_uniformHammingGraph_update u j₀ (hshare j₀).symm, ?_⟩
    refine not_adj_of_two_diff hk₁₂ ?_ ?_
    · simp [hk₁_ne, (hshare k₁).symm]
    · simp [hk₂_ne, (hshare k₂).symm]

private theorem isPleat_uniformHammingGraph_of_three_le_alph {d q : ℕ}
    (hd : 2 ≤ d) (hq : 3 ≤ q) : (uniformHammingGraph d q).IsPleat := by
  rw [isPleat_iff]
  intro u v huv
  obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp huv
  have hex_coord : ∃ j₁ : Fin d, j₁ ≠ j₂ := by
    by_cases h0 : j₂ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by simp [h0, Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨j₁, hj₁₂⟩ := hex_coord
  have hex_val : ∃ c : Fin q, c ≠ u j₁ ∧ c ≠ v j₁ := by
    have hcard : ({u j₁, v j₁} : Finset (Fin q)).card < Fintype.card (Fin q) := by
      have hle : ({u j₁, v j₁} : Finset (Fin q)).card ≤ 2 := by
        calc ({u j₁, v j₁} : Finset (Fin q)).card
            ≤ ({v j₁} : Finset (Fin q)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      rw [Fintype.card_fin]; omega
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  obtain ⟨c, hcu, hcv⟩ := hex_val
  refine ⟨Function.update u j₁ c, adj_uniformHammingGraph_update u j₁ hcu, ?_⟩
  refine not_adj_of_two_diff hj₁₂ ?_ ?_
  · simpa using hcv.symm
  · simp [hj₁₂.symm, hj₂.symm]

/-- A uniform Hamming graph $H(d, q)$ is a pleat if and only if $(d, q) \ne (2, 2)$. -/
theorem isPleat_uniformHammingGraph_iff (d q : ℕ) :
    (uniformHammingGraph d q).IsPleat ↔ ¬ (d = 2 ∧ q = 2) := by
  constructor
  · rintro hp ⟨rfl, rfl⟩
    exact not_isPleat_uniformHammingGraph_two_two hp
  · intro hne
    by_cases hq1 : q ≤ 1
    · rw [isPleat_iff]
      intro u v huv
      exfalso
      apply huv
      funext i
      exact Fin.ext (by have := (u i).isLt; have := (v i).isLt; omega)
    · by_cases hd0 : d = 0
      · subst hd0
        rw [isPleat_iff]
        intro u v huv
        exact (huv (funext fun i ↦ i.elim0)).elim
      · by_cases hd1 : d = 1
        · subst hd1
          rw [isPleat_iff]
          intro u v huv
          refine ⟨v, ?_, (uniformHammingGraph 1 q).loopless.irrefl v⟩
          rw [uniformHammingGraph_adj]
          refine ⟨0, fun h0 ↦ huv (funext fun i ↦ ?_), fun j hj ↦ ?_⟩
          · have hi : i = 0 := Fin.ext (by omega)
            subst hi; exact h0
          · exact (hj (Fin.ext (by omega))).elim
        · by_cases hd3 : 3 ≤ d
          · exact isPleat_uniformHammingGraph_of_three_le_dim hd3 (by omega)
          · have hd2 : d = 2 := by omega
            have hq3 : 3 ≤ q := by omega
            exact isPleat_uniformHammingGraph_of_three_le_alph (by omega) hq3

/-- Worked example in $H(3, 2)$: for $a = (0, 1, 0)$, the vertex $x = (0, 0, 0)$ shares a
coordinate with $a$, the vertex $y = (1, 0, 1)$ differs from $a$ in all coordinates, and
$b = (0, 1, 1)$ is adjacent to $a$ while adjacent to neither $x$ nor $y$. -/
theorem pleat_witness_uniformHammingGraph_three_two :
    let a : Fin 3 → Fin 2 := ![0, 1, 0]
    let b : Fin 3 → Fin 2 := ![0, 1, 1]
    let x : Fin 3 → Fin 2 := ![0, 0, 0]
    let y : Fin 3 → Fin 2 := ![1, 0, 1]
    a ≠ x ∧ a ≠ y ∧ (∃ i : Fin 3, a i = x i) ∧ (∀ i : Fin 3, a i ≠ y i) ∧
      (uniformHammingGraph 3 2).Adj a b ∧
      ¬ (uniformHammingGraph 3 2).Adj x b ∧
      ¬ (uniformHammingGraph 3 2).Adj y b := by
  dsimp only
  refine ⟨?_, ?_, ⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (congrFun h 1) (by decide)
  · intro h; exact absurd (congrFun h 0) (by decide)
  · intro i; fin_cases i <;> decide
  · rw [uniformHammingGraph_adj]
    refine ⟨2, by decide, fun j hj ↦ ?_⟩
    revert hj; fin_cases j <;> decide
  · exact not_adj_of_two_diff (i := 1) (j := 2) (by decide) (by decide) (by decide)
  · exact not_adj_of_two_diff (i := 0) (j := 1) (by decide) (by decide) (by decide)

/-- Worked example in $H(2, 3)$: for $u = (1, 1)$ and $t = (1, 2)$, the vertex $v = (2, 1)$ is
adjacent to $u$ and not adjacent to $t$, and $H(2, 3)$ is a pleat. -/
theorem pleat_witness_uniformHammingGraph_two_three :
    let u : Fin 2 → Fin 3 := ![1, 1]
    let t : Fin 2 → Fin 3 := ![1, 2]
    let v : Fin 2 → Fin 3 := ![2, 1]
    u ≠ t ∧ (uniformHammingGraph 2 3).Adj u v ∧ ¬ (uniformHammingGraph 2 3).Adj t v ∧
      (uniformHammingGraph 2 3).IsPleat := by
  dsimp only
  refine ⟨?_, ?_, ?_, (isPleat_uniformHammingGraph_iff 2 3).mpr (by omega)⟩
  · intro h; exact absurd (congrFun h 1) (by decide)
  · rw [uniformHammingGraph_adj]
    refine ⟨0, by decide, fun j hj ↦ ?_⟩
    revert hj; fin_cases j <;> decide
  · exact not_adj_of_two_diff (i := 0) (j := 1) (by decide) (by decide) (by decide)

end Pleat

/-! ### 2. Dimension Reduction for Binary Hamming Graphs $H(d, 2)$ -/

section DimensionReduction

/-- The subgraph inclusion $H(d, 2) \hookrightarrow H(d + 1, 2)$ appending a trailing `0`
coordinate via `Fin.snoc`. -/
def embedBinaryInit (d : ℕ) :
    uniformHammingGraph d 2 →g uniformHammingGraph (d + 1) 2 where
  toFun x := Fin.snoc x 0
  map_rel' {x y} h := by
    obtain ⟨i, hne, heq⟩ := uniformHammingGraph_adj.mp h
    rw [uniformHammingGraph_adj]
    refine ⟨i.castSucc, by simpa using hne, fun k ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j hj ↦ ?_) k
    · intro _; simp
    · have hji : j ≠ i := fun h' ↦ hj (congrArg Fin.castSucc h')
      simpa using heq j hji

/-- Evaluation of `embedBinaryInit`. -/
@[simp] theorem embedBinaryInit_apply (d : ℕ) (x : Fin d → Fin 2) :
    embedBinaryInit d x = Fin.snoc x 0 := by rfl

/-- `embedBinaryInit d` maps `origin d` to `origin (d + 1)`. -/
theorem embedBinaryInit_origin (d : ℕ) :
    embedBinaryInit d (origin d) = origin (d + 1) := by
  funext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp

private def lastOneCount {d : ℕ} :
    ∀ {u v : Fin (d + 1) → Fin 2}, (uniformHammingGraph (d + 1) 2).Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons _ p => (if u (Fin.last d) = 1 then 1 else 0) + lastOneCount p

private theorem lastOneCount_append {d : ℕ} {u v w : Fin (d + 1) → Fin 2}
    (p : (uniformHammingGraph (d + 1) 2).Walk u v)
    (q : (uniformHammingGraph (d + 1) 2).Walk v w) :
    lastOneCount (p.append q) = lastOneCount p + lastOneCount q := by
  induction p with
  | nil => simp [lastOneCount]
  | cons _ p ih => simp [lastOneCount, ih, Nat.add_assoc]

private theorem fin_two_eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a <;> first | rfl | exact (h rfl).elim

private theorem fin_two_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> first | rfl | exact (h rfl).elim

private theorem start_last_eq_zero_of_lastOneCount_eq_zero {d : ℕ}
    {u v : Fin (d + 1) → Fin 2} (w : (uniformHammingGraph (d + 1) 2).Walk u v)
    (hv : v (Fin.last d) = 0) (hw : lastOneCount w = 0) : u (Fin.last d) = 0 := by
  cases w with
  | nil => exact hv
  | cons _ p =>
    simp only [lastOneCount, Nat.add_eq_zero_iff] at hw
    exact fin_two_eq_zero_of_ne_one fun h1 ↦ by simp [h1] at hw

private theorem embedBinaryInit_init_eq {d : ℕ} {x : Fin (d + 1) → Fin 2}
    (hx : x (Fin.last d) = 0) : embedBinaryInit d (Fin.init x) = x := by
  funext k
  refine Fin.lastCases (by simp [hx]) (fun j ↦ by simp [Fin.init]) k

private def liftBinaryInit {d : ℕ} :
    ∀ {u v : Fin (d + 1) → Fin 2} (w : (uniformHammingGraph (d + 1) 2).Walk u v),
      v (Fin.last d) = 0 → lastOneCount w = 0 →
      (uniformHammingGraph d 2).Walk (Fin.init u) (Fin.init v)
  | _, _, .nil, _, _ => .nil
  | u, v, .cons (v := y) hadj p, hv, hw =>
    have hu0 : u (Fin.last d) = 0 :=
      start_last_eq_zero_of_lastOneCount_eq_zero (.cons hadj p) hv hw
    have hp0 : lastOneCount p = 0 := by
      simp only [lastOneCount, Nat.add_eq_zero_iff] at hw
      exact hw.2
    have hy0 : y (Fin.last d) = 0 :=
      start_last_eq_zero_of_lastOneCount_eq_zero p hv hp0
    have hadj' : (uniformHammingGraph d 2).Adj (Fin.init u) (Fin.init y) := by
      obtain ⟨k, hne, heq⟩ := uniformHammingGraph_adj.mp hadj
      rw [uniformHammingGraph_adj]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k hne heq
      · intro hne _; exact absurd (hu0.trans hy0.symm) hne
      · intro hne heq
        refine ⟨i, hne, fun j hj ↦ ?_⟩
        exact heq j.castSucc fun h ↦ hj (Fin.castSucc_injective d h)
    Walk.cons hadj' (liftBinaryInit p hv hp0)

private theorem liftBinaryInit_map_support {d : ℕ} {u v : Fin (d + 1) → Fin 2}
    (w : (uniformHammingGraph (d + 1) 2).Walk u v) (hv : v (Fin.last d) = 0)
    (hw : lastOneCount w = 0) :
    ((liftBinaryInit w hv hw).map (embedBinaryInit d)).support = w.support := by
  induction w with
  | nil =>
    simp [liftBinaryInit, embedBinaryInit_init_eq hv]
  | @cons u y v hadj p ih =>
    have hu0 : u (Fin.last d) = 0 :=
      start_last_eq_zero_of_lastOneCount_eq_zero (.cons hadj p) hv hw
    have hp0 : lastOneCount p = 0 := by
      simp only [lastOneCount, Nat.add_eq_zero_iff] at hw
      exact hw.2
    simp only [liftBinaryInit, Walk.map_cons, Walk.support_cons, List.cons.injEq]
    exact ⟨embedBinaryInit_init_eq hu0, ih hv hp0⟩

private theorem exists_first_lastOne_decomp {d : ℕ} {u v : Fin (d + 1) → Fin 2}
    (w : (uniformHammingGraph (d + 1) 2).Walk u v)
    (hu : u (Fin.last d) = 0) (hv : v (Fin.last d) = 0) (hpos : 0 < lastOneCount w) :
    ∃ (a b c : Fin (d + 1) → Fin 2)
      (p : (uniformHammingGraph (d + 1) 2).Walk u a)
      (hab : (uniformHammingGraph (d + 1) 2).Adj a b)
      (hbc : (uniformHammingGraph (d + 1) 2).Adj b c)
      (q : (uniformHammingGraph (d + 1) 2).Walk c v),
      a (Fin.last d) = 0 ∧ b (Fin.last d) = 1 ∧
      w = p.append (.cons hab (.cons hbc q)) := by
  induction w with
  | nil => simp [lastOneCount] at hpos
  | @cons u y v h1 w1 ih =>
    have hpos1 : 0 < lastOneCount w1 := by
      simpa [lastOneCount, hu] using hpos
    by_cases hy0 : y (Fin.last d) = 0
    · obtain ⟨a, b, c, p, hab, hbc, q, ha, hb, hw1⟩ := ih hy0 hv hpos1
      exact ⟨a, b, c, .cons h1 p, hab, hbc, q, ha, hb, by rw [hw1]; rfl⟩
    · have hy1 : y (Fin.last d) = 1 := fin_two_eq_one_of_ne_zero hy0
      cases w1 with
      | nil =>
        have : (1 : Fin 2) = 0 := hy1.symm.trans hv
        exact absurd this (by decide)
      | @cons _ c _ h2 q =>
        exact ⟨u, y, c, .nil, h1, h2, q, hu, hy1, rfl⟩

private theorem reduce_lastOneCount_step {d : ℕ} {u v : Fin (d + 1) → Fin 2}
    (w : (uniformHammingGraph (d + 1) 2).Walk u v)
    (hu : u (Fin.last d) = 0) (hv : v (Fin.last d) = 0) (hpos : 0 < lastOneCount w) :
    ∃ w₁ : (uniformHammingGraph (d + 1) 2).Walk u v,
      w.XHomotopic w₁ ∧ lastOneCount w₁ < lastOneCount w := by
  obtain ⟨a, b, c, p, hab, hbc, q, ha, hb, rfl⟩ := exists_first_lastOne_decomp w hu hv hpos
  have hab_diff : diffCoord hab = Fin.last d :=
    diffCoord_eq_of_ne hab (by rw [ha, hb]; decide)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases hc0 : c (Fin.last d) = 0
  · have hbc_diff : diffCoord hbc = Fin.last d :=
      diffCoord_eq_of_ne hbc (by rw [hb, hc0]; decide)
    have hca : c = a := by
      funext j
      by_cases hj : j = Fin.last d
      · subst hj; exact hc0.trans ha.symm
      · have h1 : a j = b j := eq_of_ne_diffCoord hab (hab_diff.symm ▸ hj)
        have h2 : b j = c j := eq_of_ne_diffCoord hbc (hbc_diff.symm ▸ hj)
        exact (h1.trans h2).symm
    subst c
    refine ⟨p.append q, .prune ?_, ?_⟩
    · rw [Walk.pruneStep_def]
      exact ⟨a, b, p, hab, q, rfl, rfl⟩
    · simp only [lastOneCount_append, lastOneCount, ha, hb, h01, ↓reduceIte]
      omega
  · have hc1 : c (Fin.last d) = 1 := fin_two_eq_one_of_ne_zero hc0
    let b' : Fin (d + 1) → Fin 2 := Function.update c (Fin.last d) 0
    have hbb' : b ≠ b' := by
      intro h
      have hlast := congrFun h (Fin.last d)
      simp [b', hb] at hlast
    have hb'c : (uniformHammingGraph (d + 1) 2).Adj b' c :=
      (adj_uniformHammingGraph_update c (Fin.last d) (by rw [hc1]; decide)).symm
    have hbc_ne_last : diffCoord hbc ≠ Fin.last d := by
      rw [ne_eq, diffCoord_eq_iff]
      exact not_not.mpr (hb.trans hc1.symm)
    have hab' : (uniformHammingGraph (d + 1) 2).Adj a b' := by
      rw [uniformHammingGraph_adj]
      refine ⟨diffCoord hbc, ?_, fun k hk ↦ ?_⟩
      · have ha_eq : a (diffCoord hbc) = b (diffCoord hbc) :=
          eq_of_ne_diffCoord hab (hab_diff.symm ▸ hbc_ne_last)
        have hb'_eq : b' (diffCoord hbc) = c (diffCoord hbc) :=
          Function.update_of_ne hbc_ne_last _ _
        rw [ha_eq, hb'_eq]
        exact diffCoord_ne hbc
      · by_cases hkl : k = Fin.last d
        · subst hkl; simp [b', ha]
        · have h1 : a k = b k := eq_of_ne_diffCoord hab (hab_diff.symm ▸ hkl)
          have h2 : b k = c k := eq_of_ne_diffCoord hbc hk
          have h3 : b' k = c k := Function.update_of_ne hkl _ _
          exact h1.trans (h2.trans h3.symm)
    refine ⟨p.append (.cons hab' (.cons hb'c q)), .spider ?_, ?_⟩
    · rw [Walk.spiderStep_def]
      exact ⟨a, b, b', c, p, hab, hbc, hab', hb'c, q, hbb', rfl, rfl⟩
    · have hb'0 : b' (Fin.last d) = 0 := by simp [b']
      simp only [lastOneCount_append, lastOneCount, ha, hb, hb'0, h01, ↓reduceIte]
      omega

/-- **Dimension reduction for binary Hamming graphs**: every closed walk at the origin in
$H(d + 1, 2)$ is $\times$-homotopic rel endpoints to a closed walk lying in the embedded
$H(d, 2)$ subgraph of vertices with trailing coordinate `0`. -/
theorem binaryHamming_dimensionReduction (d : ℕ)
    (w : (uniformHammingGraph (d + 1) 2).Walk (origin (d + 1)) (origin (d + 1))) :
    ∃ w' : (uniformHammingGraph d 2).Walk (origin d) (origin d),
      w.XHomotopic
        ((w'.map (embedBinaryInit d)).copy (embedBinaryInit_origin d)
          (embedBinaryInit_origin d)) := by
  suffices ∀ (n : ℕ)
      (w : (uniformHammingGraph (d + 1) 2).Walk (origin (d + 1)) (origin (d + 1))),
      lastOneCount w = n →
      ∃ w' : (uniformHammingGraph d 2).Walk (origin d) (origin d),
        w.XHomotopic
          ((w'.map (embedBinaryInit d)).copy (embedBinaryInit_origin d)
            (embedBinaryInit_origin d)) from
    this (lastOneCount w) w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hcnt
    by_cases hn : n = 0
    · subst hn
      have hinit : Fin.init (origin (d + 1) (q := 2)) = origin d := by
        funext i; simp [Fin.init]
      let w' : (uniformHammingGraph d 2).Walk (origin d) (origin d) :=
        (liftBinaryInit w (by simp) hcnt).copy hinit hinit
      refine ⟨w', ?_⟩
      have heq :
          ((w'.map (embedBinaryInit d)).copy (embedBinaryInit_origin d)
            (embedBinaryInit_origin d)) = w := by
        apply Walk.ext_support
        have hsupp : ((w'.map (embedBinaryInit d)).copy (embedBinaryInit_origin d)
            (embedBinaryInit_origin d)).support =
            ((liftBinaryInit w (by simp) hcnt).map (embedBinaryInit d)).support := by
          simp [w', Walk.support_copy, Walk.support_map]
        exact hsupp.trans (liftBinaryInit_map_support w (by simp) hcnt)
      rw [heq]
      exact .refl w
    · obtain ⟨w₁, hx, hlt⟩ := reduce_lastOneCount_step w (by simp) (by simp) (by omega)
      obtain ⟨w', hw'⟩ := ih (lastOneCount w₁) (hcnt ▸ hlt) w₁ rfl
      exact ⟨w', hx.trans hw'⟩

/-- Concrete $H(3, 2)$ spider-move example: the length-$2$ walk `((0,0,0), (0,0,1), (0,1,1))`
spiders to `((0,0,0), (0,1,0), (0,1,1))`, shifting the middle vertex into the zero-last-coordinate
$H(2, 2)$ face. -/
theorem spiderStep_binaryHamming_three_example :
    let v000 : Fin 3 → Fin 2 := ![0, 0, 0]
    let v001 : Fin 3 → Fin 2 := ![0, 0, 1]
    let v010 : Fin 3 → Fin 2 := ![0, 1, 0]
    let v011 : Fin 3 → Fin 2 := ![0, 1, 1]
    ∃ (h1 : (uniformHammingGraph 3 2).Adj v000 v001)
      (h2 : (uniformHammingGraph 3 2).Adj v001 v011)
      (h3 : (uniformHammingGraph 3 2).Adj v000 v010)
      (h4 : (uniformHammingGraph 3 2).Adj v010 v011),
      (Walk.cons h1 (Walk.cons h2 .nil)).SpiderStep (Walk.cons h3 (Walk.cons h4 .nil)) := by
  dsimp only
  have hadj : ∀ (x y : Fin 3 → Fin 2), hammingDist x y = 1 → (uniformHammingGraph 3 2).Adj x y :=
    fun _ _ h ↦ uniformHammingGraph_adj_iff_hammingDist_eq_one.mpr h
  have h1 : (uniformHammingGraph 3 2).Adj ![0, 0, 0] ![0, 0, 1] := hadj _ _ (by decide)
  have h2 : (uniformHammingGraph 3 2).Adj ![0, 0, 1] ![0, 1, 1] := hadj _ _ (by decide)
  have h3 : (uniformHammingGraph 3 2).Adj ![0, 0, 0] ![0, 1, 0] := hadj _ _ (by decide)
  have h4 : (uniformHammingGraph 3 2).Adj ![0, 1, 0] ![0, 1, 1] := hadj _ _ (by decide)
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [Walk.spiderStep_def]
  exact ⟨![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], .nil, h1, h2, h3, h4, .nil,
    fun h ↦ absurd (congrFun h 1) (by decide), rfl, rfl⟩

end DimensionReduction

/-! ### 3. Triviality of $\Pi(H(d, 2), \mathbf{0})$ -/

section TrivialFundamentalGroup

private theorem xHomotopic_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {w₁ w₂ : G.Walk u v} (h : w₁.XHomotopic w₂) (hu : u = u') (hv : v = v') :
    (w₁.copy hu hv).XHomotopic (w₂.copy hu hv) := by
  subst hu; subst hv; exact h

private theorem copy_nil_eq_nil {V : Type*} {G : SimpleGraph V} {u v : V} (h : u = v) :
    ((.nil : G.Walk u u).copy h h) = .nil := by
  subst h; rfl

/-- Every closed walk starting and ending at the origin in the binary Hamming graph $H(d, 2)$ is
$\times$-homotopic rel endpoints to the trivial walk. -/
theorem binaryHamming_closedWalk_xHomotopic_nil (d : ℕ)
    (w : (uniformHammingGraph d 2).Walk (origin d) (origin d)) :
    w.XHomotopic .nil := by
  induction d with
  | zero =>
    cases w with
    | nil => exact .refl .nil
    | cons hadj _ =>
      exact ((uniformHammingGraph 0 2).ne_of_adj hadj (funext fun i ↦ i.elim0)).elim
  | succ d ih =>
    obtain ⟨w', hw'⟩ := binaryHamming_dimensionReduction d w
    have hmap : (w'.map (embedBinaryInit d)).XHomotopic .nil := by
      simpa [Walk.map_nil] using (ih w').map (embedBinaryInit d)
    have hcopy :=
      xHomotopic_copy hmap (embedBinaryInit_origin d) (embedBinaryInit_origin d)
    rw [copy_nil_eq_nil] at hcopy
    exact hw'.trans hcopy

/-- The $\times$-homotopy fundamental group $\Pi(H(d, 2), \mathbf{0})$ is a subsingleton. -/
theorem subsingleton_timesFundamentalGroup_binaryHamming (d : ℕ) :
    Subsingleton (timesFundamentalGroup (uniformHammingGraph d 2) (origin d)) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quotient.inductionOn with
  | h w₁ =>
    induction b using Quotient.inductionOn with
    | h w₂ =>
      rw [← RelHomotopyClass.mk_def, ← RelHomotopyClass.mk_def,
        timesFundamentalGroup_mk_eq_mk_iff]
      exact (binaryHamming_closedWalk_xHomotopic_nil d w₁).trans
        (binaryHamming_closedWalk_xHomotopic_nil d w₂).symm

/-- Explicit group isomorphism $\Pi(H(d, 2), \mathbf{0}) \cong \{1\}$ with the trivial group
`PUnit`. -/
def timesFundamentalGroupBinaryHammingMulEquiv (d : ℕ) :
    timesFundamentalGroup (uniformHammingGraph d 2) (origin d) ≃* PUnit where
  toFun _ := PUnit.unit
  invFun _ := 1
  left_inv _ :=
    have : Subsingleton (timesFundamentalGroup (uniformHammingGraph d 2) (origin d)) :=
      subsingleton_timesFundamentalGroup_binaryHamming d
    Subsingleton.elim _ _
  right_inv _ := rfl
  map_mul' _ _ := rfl

end TrivialFundamentalGroup

end Papers.arxiv_2308_02938
