module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2305_03540.BalancedNeighborhood

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Erratum 1 Counterexample: $k$-Extended Suns Without Induced $3$-Suns

Formal counterexamples on genuine `SimpleGraph` carriers for Erratum 1 (`main.tex` line 111
remark claiming every $k$-extended sun contains an induced $3$-sun) in Ravindra, Ghosh, and
Abraham, *Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`).

## Main declarations

- `completeSunFin`, `isChordal_completeSunFin`, `isExtendedSun_completeSunFin`:
  canonical triangulated $k$-extended sun with complete core $K_k$ on `Fin k ⊕ Fin k`.
- `not_hasInducedSun_three_sunGraphFin_four`, `not_hasInducedSun_three_completeSunFin`:
  neither the $4$-sun `sunGraphFin 4` nor `completeSunFin k` (`k ≥ 4`) contains an induced $3$-sun.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), line 111.

## Formalization Notes

Formal counterexamples for Erratum 1 of `arXiv:2305.03540v1`.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

section Helpers

private lemma fin_ne_add_one_err1 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 := by
  intro h; have hv := congrArg Fin.val (add_left_cancel (show i + 1 = i + 0 by simpa using h.symm))
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

lemma errata_isChordless_rotate {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w : V}
    {c : G.Walk u u} (hcl : c.IsChordless) (hw : w ∈ c.support) : (c.rotate w hw).IsChordless :=
  Walk.isChordless_iff_forall_mem_edges.mpr fun _ _ hx hy hxy ↦
    (c.rotate_edges w hw).mem_iff.mpr (hcl.mem_edges
      ((c.mem_support_rotate_iff w hw).mp hx) ((c.mem_support_rotate_iff w hw).mp hy) hxy)

/-- No simplicial vertex can lie on a chordless cycle of length at least `4`. -/
lemma errata_not_isSimplicial_of_mem_support_isChordless {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hlen : 4 ≤ c.length) (hcl : c.IsChordless)
    {w : V} (hw : w ∈ c.support) (hw_simp : G.IsSimplicial w) : False := by
  classical
  let c' := c.rotate w hw; have hc' : c'.IsCycle := hc.rotate hw
  have hlen' : 4 ≤ c'.length := by simpa [c'] using hlen
  have h1 : G.Adj w (c'.getVert 1) := by
    have := c'.adj_getVert_succ (i := 0) (by omega); rwa [c'.getVert_zero] at this
  have hp : G.Adj w (c'.getVert (c'.length - 1)) := by
    simpa [Walk.penultimate] using (c'.adj_penultimate hc'.not_nil).symm
  have hne : c'.getVert 1 ≠ c'.getVert (c'.length - 1) := fun h ↦ by
    have := hc'.getVert_injOn' (by dsimp; omega) (by dsimp; omega) h; omega
  obtain ⟨r, hr, heq⟩ := c'.mk_mem_edges_iff_exists.mp ((errata_isChordless_rotate hcl hw).mem_edges
    (c'.getVert_mem_support 1) (c'.getVert_mem_support (c'.length - 1)) (hw_simp h1 hp hne))
  have hcheck {a b : ℕ} (ha : a = 1 ∨ a = c'.length - 1) (hb : b = 1 ∨ b = c'.length - 1)
      (hra : c'.getVert r = c'.getVert a) (hrb : c'.getVert (r + 1) = c'.getVert b) : False := by
    have h1a : r = a := hc'.getVert_injOn' (by dsimp; omega) (by dsimp; omega) hra
    by_cases hrlast : r + 1 = c'.length
    · have h0b := hc'.getVert_injOn' (by dsimp; omega) (by dsimp; omega)
        ((c'.getVert_zero.trans c'.getVert_length.symm).trans (hrlast ▸ hrb)); omega
    · have hrb' := hc'.getVert_injOn' (by dsimp; omega) (by dsimp; omega) hrb; omega
  rcases Sym2.eq_iff.mp heq with ⟨hra, hrb⟩ | ⟨hra, hrb⟩
  exacts [hcheck (Or.inl rfl) (Or.inr rfl) hra hrb, hcheck (Or.inr rfl) (Or.inl rfl) hra hrb]

/-- Unpacks an induced `3`-sun in `G` into core and simplicial maps `Fin 3 → V`. -/
lemma errata_exists_three_sun_witness {V : Type*} {G : SimpleGraph V} (h : HasInducedSun G 3) :
    ∃ v u : Fin 3 → V, Function.Injective (Sum.elim v u) ∧
      (∀ i : Fin 3, G.Adj (v i) (v (i + 1))) ∧
      (∀ i j : Fin 3, G.Adj (u i) (v j) ↔ j = i ∨ j = i + 1) := by
  rw [hasInducedSun_iff] at h; obtain ⟨S, hS⟩ := h; rw [isSun_iff] at hS
  obtain ⟨_, v', u', hbij, hv', hu'⟩ := hS
  refine ⟨fun i ↦ (v' i).1, fun i ↦ (u' i).1, fun a b heq ↦ hbij.injective
    (by rcases a with a | a <;> rcases b with b | b <;> exact Subtype.ext heq),
    fun i ↦ hv' i, fun i j ↦ ?_⟩
  have hinj : Function.Injective v' := fun i j hij ↦
    Sum.inl.inj (hbij.injective (show Sum.elim v' u' (.inl i) = Sum.elim v' u' (.inl j) from hij))
  simpa [hinj.eq_iff] using hu' i (v' j)

/-- A core vertex `v r` of a `3`-sun cannot have its neighborhood contained in `{a, b}`. -/
lemma errata_not_mem_two_set_of_three_sun_core {V : Type*} {G : SimpleGraph V}
    {v u : Fin 3 → V} (hinj : Function.Injective (Sum.elim v u))
    (hv : ∀ i : Fin 3, G.Adj (v i) (v (i + 1)))
    (hu : ∀ i j : Fin 3, G.Adj (u i) (v j) ↔ j = i ∨ j = i + 1)
    (r : Fin 3) {a b : V} (hsub : ∀ w : V, G.Adj (v r) w → w = a ∨ w = b) : False := by
  have h1 : G.Adj (v r) (v (r + 1)) := hv r
  have h2 : G.Adj (v r) (v (r + 2)) :=
    ((show (r + 2) + 1 = r by fin_cases r <;> decide) ▸ hv (r + 2)).symm
  have h3 : G.Adj (v r) (u r) := ((hu r r).mpr (Or.inl rfl)).symm
  have hne12 : v (r + 1) ≠ v (r + 2) := fun h ↦ by
    have h' := Sum.inl.inj (hinj (show Sum.elim v u (.inl (r + 1)) =
      Sum.elim v u (.inl (r + 2)) from h))
    fin_cases r <;> simp at h'
  have hne13 : v (r + 1) ≠ u r := fun h ↦
    by cases hinj (show Sum.elim v u (.inl (r + 1)) = Sum.elim v u (.inr r) from h)
  have hne23 : v (r + 2) ≠ u r := fun h ↦
    by cases hinj (show Sum.elim v u (.inl (r + 2)) = Sum.elim v u (.inr r) from h)
  rcases hsub _ h1 with h1a | h1b <;> rcases hsub _ h2 with h2a | h2b <;>
    rcases hsub _ h3 with h3a | h3b <;> first
    | exact hne12 (h1a.trans h2a.symm) | exact hne12 (h1b.trans h2b.symm)
    | exact hne13 (h1a.trans h3a.symm) | exact hne13 (h1b.trans h3b.symm)
    | exact hne23 (h2a.trans h3a.symm) | exact hne23 (h2b.trans h3b.symm)

end Helpers

/-! ### Erratum 1 (`main.tex` line 111 remark: 3-sun in every $k$-extended sun) -/

section Erratum1

/-- Canonical $k$-extended sun with complete core $K_k$ on `Fin k ⊕ Fin k` (`[NeZero k]`). -/
def completeSunFin (k : ℕ) [NeZero k] : SimpleGraph (Fin k ⊕ Fin k) where
  Adj | .inl i, .inl j => i ≠ j
      | .inr i, .inl w => w = i ∨ w = i + 1
      | .inl w, .inr i => w = i ∨ w = i + 1
      | .inr _, .inr _ => False
  symm := ⟨by rintro (i | i) (j | j) h; exacts [h.symm, h, h, h]⟩
  loopless := ⟨by rintro (i | i) h; exacts [h rfl, h]⟩

/-- Decidability of adjacency in `completeSunFin k`. -/
instance instDecidableRelCompleteSunFinAdj (k : ℕ) [NeZero k] :
    DecidableRel (completeSunFin k).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inr i, .inl w => inferInstanceAs (Decidable (w = i ∨ w = i + 1))
  | .inl w, .inr i => inferInstanceAs (Decidable (w = i ∨ w = i + 1))
  | .inr _, .inr _ => isFalse id

lemma completeSunFin_def (k : ℕ) [NeZero k] :
    completeSunFin k =
      ⟨fun | .inl i, .inl j => i ≠ j | .inr i, .inl w => w = i ∨ w = i + 1
           | .inl w, .inr i => w = i ∨ w = i + 1 | .inr _, .inr _ => False,
        (completeSunFin k).symm, (completeSunFin k).loopless⟩ := rfl

@[simp, grind =] lemma completeSunFin_adj_inl_inl {k : ℕ} [NeZero k] (i j : Fin k) :
    (completeSunFin k).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl
@[simp, grind =] lemma completeSunFin_adj_inr_inl {k : ℕ} [NeZero k] (i w : Fin k) :
    (completeSunFin k).Adj (.inr i) (.inl w) ↔ w = i ∨ w = i + 1 := Iff.rfl
@[simp, grind =] lemma completeSunFin_adj_inl_inr {k : ℕ} [NeZero k] (w i : Fin k) :
    (completeSunFin k).Adj (.inl w) (.inr i) ↔ w = i ∨ w = i + 1 := Iff.rfl
@[simp, grind =] lemma completeSunFin_adj_inr_inr {k : ℕ} [NeZero k] (i j : Fin k) :
    (completeSunFin k).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

/-- Every outer vertex `.inr i` of `completeSunFin k` is simplicial. -/
lemma isSimplicial_completeSunFin_inr {k : ℕ} [NeZero k] (i : Fin k) :
    (completeSunFin k).IsSimplicial (.inr i) := by
  rintro (a | a) ha (b | b) hb hne
  exacts [(completeSunFin_adj_inl_inl a b).mpr (fun heq ↦ hne (congrArg Sum.inl heq)),
    absurd hb (by simp), absurd ha (by simp), absurd ha (by simp)]

/-- For every `k ≥ 1`, `completeSunFin k` is chordal (triangulated). -/
theorem isChordal_completeSunFin {k : ℕ} [NeZero k] : (completeSunFin k).IsChordal := by
  intro u c hc hlen hcl
  have hall : ∀ z ∈ c.support, ∃ a : Fin k, z = .inl a := fun z hz ↦ by
    rcases z with a | a
    · exact ⟨a, rfl⟩
    · exact (errata_not_isSimplicial_of_mem_support_isChordless hc hlen hcl hz
        (isSimplicial_completeSunFin_inr a)).elim
  obtain ⟨hne, hnotMem⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
  obtain ⟨a, ha⟩ := hall u c.start_mem_support
  obtain ⟨b, hb⟩ := hall (c.getVert 2) (c.getVert_mem_support 2)
  have hadj : (completeSunFin k).Adj u (c.getVert 2) := by
    have h' : (completeSunFin k).Adj (.inl a) (.inl b) := (completeSunFin_adj_inl_inl a b).mpr
      fun h ↦ hne (ha.trans (congrArg Sum.inl h |>.trans hb.symm))
    rwa [← ha, ← hb] at h'
  exact hnotMem (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) hadj)

/-- For every `k ≥ 3`, `completeSunFin k` is a $k$-extended sun. -/
theorem isExtendedSun_completeSunFin {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    IsExtendedSun (completeSunFin k) k := by
  rw [isExtendedSun_iff]
  refine ⟨hk, Set.range Sum.inl, Sum.inl, fun i ↦ {Sum.inr i}, Sum.inl_injective, rfl,
    fun i ↦ (completeSunFin_adj_inl_inl i (i + 1)).mpr (fin_ne_add_one_err1 hk i),
    fun i j hij ↦ Set.disjoint_singleton.mpr (Sum.inr_injective.ne hij),
    fun i ↦ Set.singleton_nonempty (Sum.inr i), fun i ↦ isClique_singleton (Sum.inr i), ?_, ?_, ?_⟩
  · ext (x | x) <;> simp
  · intro i x hx; rw [Set.mem_singleton_iff.mp hx]; exact isSimplicial_completeSunFin_inr i
  · intro i u hu w; rw [Set.mem_singleton_iff.mp hu]; rcases w with w | w
    · simp [completeSunFin_adj_inr_inl]
    · simp only [Set.mem_singleton_iff, Sum.inr.injEq, ne_eq, reduceCtorEq, or_false]
      exact ⟨fun h ↦ by simp at h, fun ⟨hw, hne⟩ ↦ (hne hw).elim⟩

/-- The `4`-sun `sunGraphFin 4` contains no induced `3`-sun. -/
theorem not_hasInducedSun_three_sunGraphFin_four : ¬ HasInducedSun (sunGraphFin 4) 3 := by
  intro h; obtain ⟨v, u, hinj, hv, hu⟩ := errata_exists_three_sun_witness h
  have hv_inl : ∀ r : Fin 3, ∃ c : Fin 4, v r = .inl c := fun r ↦ by
    rcases hv_eq : v r with c | c
    · exact ⟨c, rfl⟩
    · refine (errata_not_mem_two_set_of_three_sun_core hinj hv hu r
        (a := .inl c) (b := .inl (c + 1)) ?_).elim
      rintro (w | w) hw
      · exact (show (sunGraphFin 4).Adj (.inr c) (.inl w) → w = c ∨ w = c + 1 from id)
          (hv_eq ▸ hw) |>.imp (congrArg Sum.inl) (congrArg Sum.inl)
      · exact (hv_eq ▸ hw).elim
  choose c hc using hv_inl
  have hadj : ∀ r : Fin 3, (cycleGraph 4).Adj (c r) (c (r + 1)) := fun r ↦ by
    have hvr := hv r; rw [hc r, hc (r + 1)] at hvr
    rcases hvr.2 with h1 | h2
    · rw [h1]; exact TauCeti.cycleGraph_adj_add_one (by decide) (c r)
    · rw [h2]; exact (TauCeti.cycleGraph_adj_add_one (by decide) (c (r + 1))).symm
  have h4 := (hasInducedCycle_three_cycleGraph_iff 4).mp
    ((hasInducedCycle_three_iff _).mpr ⟨c 0, c 1, c 2, hadj 0, hadj 1, hadj 2⟩)
  omega

/-- For every `k ≥ 4`, the triangulated $k$-extended sun `completeSunFin k` contains no induced
`3`-sun. -/
theorem not_hasInducedSun_three_completeSunFin {k : ℕ} [NeZero k] (hk : 4 ≤ k) :
    ¬ HasInducedSun (completeSunFin k) 3 := by
  have hk3 : 3 ≤ k := by omega
  intro h; obtain ⟨v, u, hinj, hv, hu⟩ := errata_exists_three_sun_witness h
  have hv_inl : ∀ r : Fin 3, ∃ c : Fin k, v r = Sum.inl c := fun r ↦ by
    rcases hv_eq : v r with c | c
    · exact ⟨c, rfl⟩
    · refine (errata_not_mem_two_set_of_three_sun_core hinj hv hu r (a := .inl c)
        (b := .inl (c + 1)) fun w hw ↦ ?_).elim
      rcases w with w | w
      · rw [hv_eq, completeSunFin_adj_inr_inl] at hw
        exact hw.imp (congrArg Sum.inl) (congrArg Sum.inl)
      · rw [hv_eq, completeSunFin_adj_inr_inr] at hw; exact hw.elim
  choose c hc using hv_inl
  have hu_inr : ∀ r : Fin 3, ∃ d : Fin k, u r = Sum.inr d := fun r ↦ by
    rcases hu_eq : u r with d | d
    · exfalso; apply (show ¬ (completeSunFin k).Adj (u r) (v (r + 2)) by
        rw [hu r (r + 2)]; fin_cases r <;> decide)
      rw [hu_eq, hc (r + 2), completeSunFin_adj_inl_inl]; intro hEq
      cases hinj (show Sum.elim v u (.inl (r + 2)) = Sum.elim v u (.inr r) by
        change v (r + 2) = u r; rw [hc (r + 2), hu_eq, hEq])
    · exact ⟨d, rfl⟩
  choose d hd using hu_inr
  have hadj : ∀ r : Fin 3, (cycleGraph k).Adj (c r) (c (r + 1)) := fun r ↦ by
    have h1 := (hu r r).mpr (Or.inl rfl); have h2 := (hu r (r + 1)).mpr (Or.inr rfl)
    rw [hd r, hc r, completeSunFin_adj_inr_inl] at h1
    rw [hd r, hc (r + 1), completeSunFin_adj_inr_inl] at h2
    have hne : c r ≠ c (r + 1) := fun hEq ↦ by
      have hcon := Sum.inl.inj (hinj (show Sum.elim v u (.inl r) = Sum.elim v u (.inl (r + 1)) by
        change v r = v (r + 1); rw [hc r, hc (r + 1), hEq]))
      fin_cases r <;> simp at hcon
    rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hne
    · rw [h1', h2']; exact TauCeti.cycleGraph_adj_add_one hk3 (d r)
    · rw [h1', h2']; exact (TauCeti.cycleGraph_adj_add_one hk3 (d r)).symm
    · exact absurd (h1'.trans h2'.symm) hne
  have hk_eq := (hasInducedCycle_three_cycleGraph_iff k).mp
    ((hasInducedCycle_three_iff _).mpr ⟨c 0, c 1, c 2, hadj 0, hadj 1, hadj 2⟩)
  omega

end Erratum1

end Papers.arxiv_2305_03540
