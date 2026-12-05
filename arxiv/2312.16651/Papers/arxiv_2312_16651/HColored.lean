module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16651.Defs

import Mathlib.Data.Finset.Card

/-!
# $H$-Colored Digraphs, $H$-Walks, $H$-Kernels, Partial $H$-Subdivisions, and $\kappa^H(D)$

This module develops the foundational $H$-colored digraph theory for Sections 2 and 3 of
`arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*, by Teresa I. Hoekstra-Mendoza,
Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under standard Lean axioms:

1. **$H$-colored digraphs, $H$-walks, and $H$-kernels** (`HColoredDigraph`, `outColorSet`,
   `IsHColorChain`, `IsHWalk`, `IsHWalkFromTo`, `HReach`, `IsHIndependent`, `IsHAbsorbent`,
   `IsHKernel`, `HasHKernel`, `monochromaticColorDigraph`, `hReach_monochromatic_iff`,
   `HasKernel.of_quasiTrans`, `HasHKernel.of_isAcyclic_monochromatic`): $H$-walks in arbitrary
   (possibly infinite) $H$-colored digraphs, equivalence of $\bot$-kernels with ordinary kernels,
   kernels in finite loopless quasi-transitive digraphs, characterization of monochromatic walks via
   transitive closure, and existence of $Kmp$ on finite acyclic colored digraphs.
2. **Full and partial $H$-subdivisions $S_H(D)$, $R_H^G(D)$, auxiliary digraph $D_R$, and
   $\kappa^H(D)$** (`FullHSubdivision`, `PartialHSubdivision`, `partialAuxDigraph`,
   `subdivideMonochromatic`, `AdmitsHKernelSubdivision`, `hKernelSubdivisionNumber`,
   `monochromaticSubdivisionNumber`): full and partial subdivisions with $H$-walk colors or
   monochromatic color preservation, the auxiliary arc-reachability digraph $D_R$, and the
   $H$-kernel subdivision number $\kappa^H(D)$.
3. **General finite feedback-arc-set $Kmp$ theorem**
   (`hasHKernel_subdivideMonochromatic_of_isAcyclic_sdiff`,
   `hKernelSubdivisionNumber_le_card_of_isAcyclic_sdiff`,
   `hasHKernel_subdivide_singleton_of_isAcyclic_sdiff`,
   `hKernelSubdivisionNumber_le_one_of_isAcyclic_sdiff`): whenever deleting an arc subset $\Lambda$
   makes a finite $m$-colored digraph acyclic, subdividing $\Lambda$ (preserving arc colors) always
   yields a digraph with a kernel by monochromatic paths ($Kmp$), so both
   $\kappa_{\mathrm{mono}}(D) \le |\Lambda|$ and $\kappa^{\Delta_C}(D) \le |\Lambda|$.

## Main declarations

- `Papers.arxiv_2312_16651.HColoredDigraph`, `Papers.arxiv_2312_16651.outColorSet`,
  `Papers.arxiv_2312_16651.IsHWalk`, `Papers.arxiv_2312_16651.HReach`,
  `Papers.arxiv_2312_16651.IsHKernel`, `Papers.arxiv_2312_16651.HasHKernel`,
  `Papers.arxiv_2312_16651.monochromaticColorDigraph`,
  `Papers.arxiv_2312_16651.hReach_monochromatic_iff`,
  `Papers.arxiv_2312_16651.HasKernel.of_quasiTrans`,
  `Papers.arxiv_2312_16651.HasHKernel.of_isAcyclic_monochromatic`
- `Papers.arxiv_2312_16651.subdivideMonochromatic`,
  `Papers.arxiv_2312_16651.FullHSubdivision`,
  `Papers.arxiv_2312_16651.PartialHSubdivision`,
  `Papers.arxiv_2312_16651.partialAuxDigraph`,
  `Papers.arxiv_2312_16651.AdmitsHKernelSubdivision`,
  `Papers.arxiv_2312_16651.hKernelSubdivisionNumber`,
  `Papers.arxiv_2312_16651.monochromaticSubdivisionNumber`
- `Papers.arxiv_2312_16651.hasHKernel_subdivideMonochromatic_of_isAcyclic_sdiff`,
  `Papers.arxiv_2312_16651.hKernelSubdivisionNumber_le_card_of_isAcyclic_sdiff`,
  `Papers.arxiv_2312_16651.hasHKernel_subdivide_singleton_of_isAcyclic_sdiff`,
  `Papers.arxiv_2312_16651.hKernelSubdivisionNumber_le_one_of_isAcyclic_sdiff`

## Source correspondence

- Introduction, Definitions 0.3–0.5 (`\label{defi2}`, lines 179–226):
  `HColoredDigraph`, `outColorSet`, `IsHWalk`, `IsHKernel`, `FullHSubdivision`,
  `AdmitsHKernelSubdivision`, `hKernelSubdivisionNumber`, `monochromaticColorDigraph`.
- Section 2.1, Definitions 2.1–2.2 (`\label{defi5}`, lines 830–851): `PartialHSubdivision`,
  `partialAuxDigraph`.

## Formalization notes

None in these foundational definitions.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

/-! ### Section 1: $H$-Colored Digraphs, $H$-Walks, and $H$-Kernels -/

section HWalksAndKernels
variable {V C : Type*}

/-- The outgoing color set
$\xi^+_D(u) = \{b \in C \mid \exists v \in V,\, D.\mathrm{Adj}\ u\ v \land c_D(u, v) = b\}$
of a vertex `u` in an $H$-colored digraph (Introduction, line 179). -/
def outColorSet (Dc : HColoredDigraph V C) (u : V) : Set C :=
  {b : C | ∃ v : V, Dc.digraph.Adj u v ∧ Dc.color u v = b}

theorem outColorSet_def (Dc : HColoredDigraph V C) (u : V) :
    outColorSet Dc u = {b : C | ∃ v : V, Dc.digraph.Adj u v ∧ Dc.color u v = b} := by rfl

@[simp, grind =]
theorem mem_outColorSet_iff {Dc : HColoredDigraph V C} {u : V} {b : C} :
    b ∈ outColorSet Dc u ↔ ∃ v : V, Dc.digraph.Adj u v ∧ Dc.color u v = b := by rfl

/-- Auxiliary predicate checking that consecutive arcs of `W` have $H$-adjacent colors. -/
def IsHColorChain (H : Digraph C) (color : V → V → C) : List V → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | x :: y :: z :: rest =>
      H.Adj (color x y) (color y z) ∧ IsHColorChain H color (y :: z :: rest)

@[simp]
theorem isHColorChain_nil (H : Digraph C) (color : V → V → C) :
    IsHColorChain H color [] := trivial

@[simp]
theorem isHColorChain_singleton (H : Digraph C) (color : V → V → C) (x : V) :
    IsHColorChain H color [x] := trivial

@[simp]
theorem isHColorChain_pair (H : Digraph C) (color : V → V → C) (x y : V) :
    IsHColorChain H color [x, y] := trivial

@[simp]
theorem isHColorChain_cons_cons_cons (H : Digraph C) (color : V → V → C)
    (x y z : V) (rest : List V) :
    IsHColorChain H color (x :: y :: z :: rest) ↔
      H.Adj (color x y) (color y z) ∧ IsHColorChain H color (y :: z :: rest) := by rfl

/-- `IsHWalk H Dc W` holds when `W : List V` is a non-trivial directed walk (`2 ≤ W.length`) in
`Dc.digraph` whose consecutive arc colors form a directed walk in `H` (Introduction, line 198). -/
def IsHWalk (H : Digraph C) (Dc : HColoredDigraph V C) (W : List V) : Prop :=
  2 ≤ W.length ∧ W.IsChain Dc.digraph.Adj ∧ IsHColorChain H Dc.color W

theorem isHWalk_def (H : Digraph C) (Dc : HColoredDigraph V C) (W : List V) :
    IsHWalk H Dc W = (2 ≤ W.length ∧ W.IsChain Dc.digraph.Adj ∧ IsHColorChain H Dc.color W) := by
  rfl

@[simp, grind =]
theorem isHWalk_iff {H : Digraph C} {Dc : HColoredDigraph V C} {W : List V} :
    IsHWalk H Dc W ↔ 2 ≤ W.length ∧ W.IsChain Dc.digraph.Adj ∧ IsHColorChain H Dc.color W := by
  rfl

/-- `IsHWalkFromTo H Dc W u v` holds when `W` is an $H$-walk starting at `u` and ending at `v`. -/
def IsHWalkFromTo (H : Digraph C) (Dc : HColoredDigraph V C) (W : List V) (u v : V) : Prop :=
  IsHWalk H Dc W ∧ W.head? = some u ∧ W.getLast? = some v

theorem isHWalkFromTo_def (H : Digraph C) (Dc : HColoredDigraph V C)
    (W : List V) (u v : V) :
    IsHWalkFromTo H Dc W u v = (IsHWalk H Dc W ∧ W.head? = some u ∧ W.getLast? = some v) := by rfl

@[simp, grind =]
theorem isHWalkFromTo_iff {H : Digraph C} {Dc : HColoredDigraph V C} {W : List V} {u v : V} :
    IsHWalkFromTo H Dc W u v ↔ IsHWalk H Dc W ∧ W.head? = some u ∧ W.getLast? = some v := by rfl

/-- Every single arc `(u, v)` of `Dc.digraph` forms a 2-vertex $H$-walk `[u, v]`. -/
theorem isHWalkFromTo_pair (H : Digraph C) {Dc : HColoredDigraph V C} {u v : V}
    (huv : Dc.digraph.Adj u v) :
    IsHWalkFromTo H Dc [u, v] u v :=
  ⟨ isHWalk_iff.mpr ⟨by simp, List.isChain_cons_cons.mpr ⟨huv, List.isChain_singleton v⟩, trivial⟩,
    rfl, rfl ⟩

/-- $H$-reachability $u \xrightarrow[D]{H} v$: existence of a (non-trivial) $uv$-$H$-walk in `Dc`
(Section 2.1, line 841). -/
def HReach (H : Digraph C) (Dc : HColoredDigraph V C) (u v : V) : Prop :=
  ∃ W : List V, IsHWalkFromTo H Dc W u v

theorem hReach_def (H : Digraph C) (Dc : HColoredDigraph V C) (u v : V) :
    HReach H Dc u v = ∃ W : List V, IsHWalkFromTo H Dc W u v := by rfl

@[grind =]
theorem hReach_iff {H : Digraph C} {Dc : HColoredDigraph V C} {u v : V} :
    HReach H Dc u v ↔ ∃ W : List V, IsHWalkFromTo H Dc W u v := by rfl

/-- Any single arc `Dc.digraph.Adj u v` implies `HReach H Dc u v`. -/
theorem HReach.of_adj (H : Digraph C) {Dc : HColoredDigraph V C} {u v : V}
    (huv : Dc.digraph.Adj u v) :
    HReach H Dc u v :=
  hReach_iff.mpr ⟨[u, v], isHWalkFromTo_pair H huv⟩

/-- When $A(H) = \emptyset$ (`H = ⊥`), $H$-walks have length `1` (i.e. `2` vertices), so `HReach`
coincides with `Dc.digraph.Adj` (Introduction, line 207). -/
@[simp]
theorem hReach_bot_iff {Dc : HColoredDigraph V C} {u v : V} :
    HReach (⊥ : Digraph C) Dc u v ↔ Dc.digraph.Adj u v := by
  constructor
  · intro h
    obtain ⟨W, hw⟩ := hReach_iff.mp h
    obtain ⟨hwk, hhead, hlast⟩ := isHWalkFromTo_iff.mp hw
    obtain ⟨hlen, hch, hcol⟩ := isHWalk_iff.mp hwk
    rcases W with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [Option.some.injEq, List.head?_cons, List.getLast?_cons_cons,
        List.getLast?_singleton] at hhead hlast
      subst hhead hlast
      exact (List.isChain_cons_cons.mp hch).1
    · exact (isHColorChain_cons_cons_cons ⊥ Dc.color x y z rest |>.mp hcol).1.elim
  · exact HReach.of_adj ⊥

/-- A subset `N : Set V` is **$H$-independent by walks** in `Dc` if there is no $H$-walk between
any pair of distinct vertices of `N` (Introduction, line 204). -/
def IsHIndependent (H : Digraph C) (Dc : HColoredDigraph V C) (N : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ N → v ∈ N → u ≠ v → ¬ HReach H Dc u v

theorem isHIndependent_def (H : Digraph C) (Dc : HColoredDigraph V C) (N : Set V) :
    IsHIndependent H Dc N = (∀ ⦃u v : V⦄, u ∈ N → v ∈ N → u ≠ v → ¬ HReach H Dc u v) := by rfl

@[simp, grind =]
theorem isHIndependent_iff {H : Digraph C} {Dc : HColoredDigraph V C} {N : Set V} :
    IsHIndependent H Dc N ↔ ∀ ⦃u v : V⦄, u ∈ N → v ∈ N → u ≠ v → ¬ HReach H Dc u v := by rfl

/-- A subset `N : Set V` is **$H$-absorbent by walks** in `Dc` if for every $u \in V \setminus N$
there exists $v \in N$ such that $u \xrightarrow[D]{H} v$ (Introduction, line 204). -/
def IsHAbsorbent (H : Digraph C) (Dc : HColoredDigraph V C) (N : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∉ N → ∃ v ∈ N, HReach H Dc u v

theorem isHAbsorbent_def (H : Digraph C) (Dc : HColoredDigraph V C) (N : Set V) :
    IsHAbsorbent H Dc N = (∀ ⦃u : V⦄, u ∉ N → ∃ v ∈ N, HReach H Dc u v) := by rfl

@[simp, grind =]
theorem isHAbsorbent_iff {H : Digraph C} {Dc : HColoredDigraph V C} {N : Set V} :
    IsHAbsorbent H Dc N ↔ ∀ ⦃u : V⦄, u ∉ N → ∃ v ∈ N, HReach H Dc u v := by rfl

/-- A subset `N : Set V` is an **$H$-kernel by walks** in `Dc` if it is both $H$-independent by
walks and $H$-absorbent by walks (Introduction, lines 204–205). -/
def IsHKernel (H : Digraph C) (Dc : HColoredDigraph V C) (N : Set V) : Prop :=
  IsHIndependent H Dc N ∧ IsHAbsorbent H Dc N

theorem isHKernel_def (H : Digraph C) (Dc : HColoredDigraph V C) (N : Set V) :
    IsHKernel H Dc N = (IsHIndependent H Dc N ∧ IsHAbsorbent H Dc N) := by rfl

@[simp, grind =]
theorem isHKernel_iff {H : Digraph C} {Dc : HColoredDigraph V C} {N : Set V} :
    IsHKernel H Dc N ↔ IsHIndependent H Dc N ∧ IsHAbsorbent H Dc N := by rfl

/-- `HasHKernel H Dc` holds if `Dc` admits at least one $H$-kernel by walks. -/
def HasHKernel (H : Digraph C) (Dc : HColoredDigraph V C) : Prop :=
  ∃ N : Set V, IsHKernel H Dc N

theorem hasHKernel_def (H : Digraph C) (Dc : HColoredDigraph V C) :
    HasHKernel H Dc = ∃ N : Set V, IsHKernel H Dc N := by rfl

@[simp, grind =]
theorem hasHKernel_iff {H : Digraph C} {Dc : HColoredDigraph V C} :
    HasHKernel H Dc ↔ ∃ N : Set V, IsHKernel H Dc N := by rfl

/-- For a loopless $H$-colored digraph, an $H$-kernel with $H = \bot$ ($A(H) = \emptyset$) is
precisely an ordinary digraph kernel (Introduction, line 207). -/
theorem isHKernel_bot_iff {Dc : HColoredDigraph V C} (hloop : Dc.digraph.IsLoopless)
    {N : Set V} :
    IsHKernel (⊥ : Digraph C) Dc N ↔ Dc.digraph.IsKernelSet N := by
  rw [isHKernel_iff, Dc.digraph.isKernelSet_iff_sdiff]
  simp only [isHIndependent_iff, isHAbsorbent_iff, hReach_bot_iff, Dc.digraph.isIndepSet_iff]
  refine and_congr ⟨fun h u hu v hv hadj ↦ h hu hv (hloop.ne_of_adj hadj) hadj,
    fun h u v hu hv _ hadj ↦ h hu hv hadj⟩ ⟨fun h u hu ↦ h hu, fun h _ hu ↦ h hu⟩

/-- Every finite loopless **quasi-transitive** digraph (`a ≠ c → D.Adj a b → D.Adj b c → D.Adj a c`)
admits a kernel. -/
theorem HasKernel.of_quasiTrans [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless)
    (hqtrans : ∀ ⦃a b c : V⦄, a ≠ c → D.Adj a b → D.Adj b c → D.Adj a c) :
    HasKernel D := by
  suffices ∀ (n : ℕ) (W : Type _) [Fintype W], Fintype.card W ≤ n →
      ∀ G : Digraph W, G.IsLoopless →
      (∀ ⦃a b c : W⦄, a ≠ c → G.Adj a b → G.Adj b c → G.Adj a c) → HasKernel G by
    let _ : Fintype V := Fintype.ofFinite V
    exact this (Fintype.card V) V le_rfl D hloop hqtrans
  intro n
  induction n with
  | zero =>
    intro W _ hcard G _ _
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard)
    exact hasKernel_iff.mpr ⟨∅, G.isKernelSet_iff_sdiff.mpr
      ⟨G.isIndepSet_iff.mpr fun u _ ↦ hempty.elim u,
       fun u _ ↦ hempty.elim u⟩⟩
  | succ n ih =>
    intro W _ hcard G hG_loop hG_qt
    by_cases hne : Nonempty W
    · classical
      let A : Digraph W := ⟨fun u v ↦ G.Adj u v ∧ ¬ G.Adj v u⟩
      have hA_trans : IsTrans W A.Adj := by
        refine ⟨fun a b c hab hbc ↦ ?_⟩
        have hac_ne : a ≠ c := fun h ↦ by
          subst h
          exact hab.2 hbc.1
        refine ⟨hG_qt hac_ne hab.1 hbc.1, fun hca ↦ ?_⟩
        have hba_ne : b ≠ a := fun h ↦ by
          subst h
          exact hG_loop _ hab.1
        exact hab.2 (hG_qt hba_ne hbc.1 hca)
      have hA_sub : ∀ {x y : W}, TransGen A.Adj x y → A.Adj x y := by
        intro x y htr
        induction htr with
        | single h => exact h
        | tail _ hyz ih_tr => exact hA_trans.trans _ _ _ ih_tr hyz
      have hA_acyc : A.IsAcyclic := fun v hvv ↦ hG_loop v (hA_sub hvv).1
      obtain ⟨s, hs⟩ := hA_acyc.exists_isSink
      have hs_symm : ∀ w : W, G.Adj s w → G.Adj w s := by
        intro w hsw
        by_contra hws
        exact hs w ⟨hsw, hws⟩
      let R : Set W := {w : W | w ≠ s ∧ ¬ G.Adj w s}
      have hcard_R : Fintype.card ↥R ≤ n := by
        have hnotR : s ∉ R := fun h ↦ h.1 rfl
        have hlt : Fintype.card ↥R < Fintype.card W := by
          rw [Fintype.card_subtype]
          exact Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
              ⟨s, Finset.mem_univ s, fun h ↦ hnotR (Finset.mem_filter.mp h).2⟩)
        omega
      have hR_loop : (G.induce R).IsLoopless := fun u hu ↦ hG_loop u.1 (Digraph.induce_adj.mp hu)
      have hR_qt : ∀ ⦃a b c : ↥R⦄, a ≠ c → (G.induce R).Adj a b → (G.induce R).Adj b c →
          (G.induce R).Adj a c :=
        fun a b c hac hab hbc ↦ Digraph.induce_adj.mpr
          (hG_qt (fun h ↦ hac (Subtype.ext h))
            (Digraph.induce_adj.mp hab) (Digraph.induce_adj.mp hbc))
      obtain ⟨K₀, hK₀⟩ := hasKernel_iff.mp (ih ↥R hcard_R (G.induce R) hR_loop hR_qt)
      obtain ⟨hind₀, habs₀⟩ := (G.induce R).isKernelSet_iff_sdiff.mp hK₀
      refine hasKernel_iff.mpr ⟨{s} ∪ Subtype.val '' K₀, G.isKernelSet_iff_sdiff.mpr
        ⟨isIndepSet_of_forall ?_, ?_⟩⟩
      · rintro u v (hu | ⟨u', hu', rfl⟩) (hv | ⟨v', hv', rfl⟩) hadj
        · rw [Set.mem_singleton_iff] at hu hv
          subst hu hv
          exact hG_loop _ hadj
        · rw [Set.mem_singleton_iff] at hu
          subst hu
          exact v'.2.2 (hs_symm v'.1 hadj)
        · rw [Set.mem_singleton_iff] at hv
          subst hv
          exact u'.2.2 hadj
        · exact (G.induce R).isIndepSet_iff.mp hind₀ hu' hv' (Digraph.induce_adj.mpr hadj)
      · intro u hu
        have hus : u ≠ s := fun h ↦ hu (Or.inl h)
        by_cases hadj_s : G.Adj u s
        · exact ⟨s, Or.inl rfl, hadj_s⟩
        · have huR : u ∈ R := ⟨hus, hadj_s⟩
          have huK₀ : (⟨u, huR⟩ : ↥R) ∉ K₀ := fun h ↦ hu (Or.inr ⟨⟨u, huR⟩, h, rfl⟩)
          obtain ⟨v', hv', hadj⟩ := habs₀ ⟨u, huR⟩ huK₀
          exact ⟨v'.1, Or.inr ⟨v', hv', rfl⟩, Digraph.induce_adj.mp hadj⟩
    · have hempty : IsEmpty W := not_nonempty_iff.mp hne
      exact hasKernel_iff.mpr ⟨∅, G.isKernelSet_iff_sdiff.mpr
        ⟨G.isIndepSet_iff.mpr fun u _ ↦ hempty.elim u,
         fun u _ ↦ hempty.elim u⟩⟩

/-- The diagonal color digraph $H = \Delta_C$ with $A(H) = \{(c, c) \mid c \in C\}$, for which
$H$-walks are monochromatic walks and $H$-kernels are kernels by monochromatic paths ($Kmp$;
Introduction line 207 and Section 3 line 1195). -/
abbrev monochromaticColorDigraph (C : Type*) : Digraph C :=
  Digraph.diagDigraph C

/-- In the monochromatic regime ($H = \Delta_C$), `HReach` is equivalent to the existence of a
color `c : C` and a positive-length monochromatic walk of color `c` from `u` to `v`. -/
theorem hReach_monochromatic_iff {Dc : HColoredDigraph V C} {u v : V} :
    HReach (monochromaticColorDigraph C) Dc u v ↔
      ∃ c : C, TransGen (fun x y ↦ Dc.digraph.Adj x y ∧ Dc.color x y = c) u v := by
  constructor
  · intro hreach
    obtain ⟨W, hw⟩ := hReach_iff.mp hreach
    obtain ⟨hwk, hhead, hlast⟩ := isHWalkFromTo_iff.mp hw
    obtain ⟨hlen, hch, hcol⟩ := isHWalk_iff.mp hwk
    have haux : ∀ (L : List V), 2 ≤ L.length → L.IsChain Dc.digraph.Adj →
        IsHColorChain (monochromaticColorDigraph C) Dc.color L →
        ∀ a b : V, L.head? = some a → L.getLast? = some b →
        ∃ c : C, (L = a :: L.tail ∧ (∀ x, L = a :: x :: L.tail.tail → Dc.color a x = c)) ∧
          TransGen (fun x y ↦ Dc.digraph.Adj x y ∧ Dc.color x y = c) a b := by
      intro L
      induction L with
      | nil => intro h; simp at h
      | cons x rest ih =>
        rcases rest with _ | ⟨y, _ | ⟨z, tail⟩⟩
        · intro h; simp at h
        · intro _ hch' _ a b ha hb
          simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
            List.getLast?_singleton] at ha hb
          subst ha hb
          have hxy := (List.isChain_cons_cons.mp hch').1
          refine ⟨Dc.color x y, ⟨rfl, fun _ h ↦ ?_⟩, .single ⟨hxy, rfl⟩⟩
          injection h with _ h2
          injection h2 with h3
          subst h3
          rfl
        · intro _ hch' hcol' a b ha hb
          simp only [List.head?_cons, Option.some.injEq] at ha
          subst ha
          have hxy : Dc.digraph.Adj x y := (List.isChain_cons_cons.mp hch').1
          have hch_rest : (y :: z :: tail).IsChain Dc.digraph.Adj :=
            (List.isChain_cons_cons.mp hch').2
          obtain ⟨hc_eq, hcol_rest⟩ :=
            isHColorChain_cons_cons_cons _ Dc.color x y z tail |>.mp hcol'
          have hb_rest : (y :: z :: tail).getLast? = some b := by simpa using hb
          obtain ⟨c, ⟨_, hfirst⟩, htr⟩ := ih (by simp) hch_rest hcol_rest y b rfl hb_rest
          have hyz_c : Dc.color y z = c := hfirst z rfl
          have hxy_c : Dc.color x y = c := hc_eq.trans hyz_c
          refine ⟨c, ⟨rfl, fun w hw ↦ ?_⟩, .head ⟨hxy, hxy_c⟩ htr⟩
          injection hw with _ h2
          injection h2 with h3
          subst h3
          exact hxy_c
    obtain ⟨c, _, htr⟩ := haux W hlen hch hcol u v hhead hlast
    exact ⟨c, htr⟩
  · rintro ⟨c, htr⟩
    have hbuild : ∀ {a b : V},
        TransGen (fun x y ↦ Dc.digraph.Adj x y ∧ Dc.color x y = c) a b →
        ∃ (w : V) (rest : List V),
          (a :: w :: rest).IsChain (fun x y ↦ Dc.digraph.Adj x y ∧ Dc.color x y = c) ∧
          (a :: w :: rest).getLast? = some b := by
      intro a b h
      induction h using TransGen.head_induction_on with
      | @single x hxb =>
        exact ⟨b, [], List.isChain_cons_cons.mpr ⟨hxb, List.isChain_singleton b⟩, rfl⟩
      | @head x y hxy _ ih =>
        obtain ⟨w, rest, hch, hlast⟩ := ih
        exact ⟨y, w :: rest, List.isChain_cons_cons.mpr ⟨hxy, hch⟩, hlast⟩
    obtain ⟨w, rest, hch_c, hlast⟩ := hbuild htr
    have hmono : ∀ L : List V,
        L.IsChain (fun x y ↦ Dc.digraph.Adj x y ∧ Dc.color x y = c) →
        L.IsChain Dc.digraph.Adj ∧ IsHColorChain (monochromaticColorDigraph C) Dc.color L := by
      intro L
      induction L with
      | nil => intro _; exact ⟨List.isChain_nil, trivial⟩
      | cons x tail ih =>
        rcases tail with _ | ⟨y, _ | ⟨z, t⟩⟩
        · intro _; exact ⟨List.isChain_singleton x, trivial⟩
        · intro h
          exact ⟨List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h).1.1,
            List.isChain_singleton y⟩, trivial⟩
        · intro h
          have hxy := (List.isChain_cons_cons.mp h).1
          have hyz := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h).2).1
          obtain ⟨hch_t, hcol_t⟩ := ih (List.isChain_cons_cons.mp h).2
          exact ⟨List.isChain_cons_cons.mpr ⟨hxy.1, hch_t⟩,
            isHColorChain_cons_cons_cons _ Dc.color x y z t |>.mpr
              ⟨hxy.2.trans hyz.2.symm, hcol_t⟩⟩
    obtain ⟨hch_d, hcol_d⟩ := hmono (u :: w :: rest) hch_c
    exact hReach_iff.mpr ⟨u :: w :: rest, isHWalkFromTo_iff.mpr
      ⟨isHWalk_iff.mpr ⟨by simp, hch_d, hcol_d⟩, rfl, hlast⟩⟩

/-- Every finite acyclic $m$-colored digraph admits a kernel by monochromatic paths ($Kmp$). -/
theorem HasHKernel.of_isAcyclic_monochromatic [Finite V] {Dc : HColoredDigraph V C}
    (hacyc : Dc.digraph.IsAcyclic) :
    HasHKernel (monochromaticColorDigraph C) Dc := by
  let R : Digraph V := { Adj := fun u v ↦ HReach (monochromaticColorDigraph C) Dc u v }
  have hsub : ∀ {u v : V}, R.Adj u v → TransGen Dc.digraph.Adj u v := by
    intro u v hR
    obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hR
    clear hR
    induction htr with
    | single h => exact .single h.1
    | @tail b d _ hbd ih => exact ih.tail hbd.1
  have hR_acyc : R.IsAcyclic := by
    intro v hvv
    have htr_sub : ∀ {x y : V}, TransGen R.Adj x y → TransGen Dc.digraph.Adj x y := by
      intro x y h
      induction h with
      | single hxy => exact hsub hxy
      | tail _ hyz ih => exact ih.trans (hsub hyz)
    exact hacyc v (htr_sub hvv)
  obtain ⟨K, hK⟩ := hasKernel_iff.mp (HasKernel.of_isAcyclic hR_acyc)
  obtain ⟨hind, habs⟩ := R.isKernelSet_iff_sdiff.mp hK
  exact hasHKernel_iff.mpr ⟨K, isHKernel_iff.mpr
    ⟨isHIndependent_iff.mpr fun u v hu hv _ hreach ↦
      R.isIndepSet_iff.mp hind hu hv hreach,
     isHAbsorbent_iff.mpr fun u hu ↦ habs u hu⟩⟩

/-- Canonical subdivision coloring of $D_\Lambda$ for an $m$-colored digraph in the monochromatic
regime ($H = \Delta_C$): each subdivided arc $a = (u, v) \in \Lambda \cap A(D)$ gives both $(u, a)$
and $(a, v)$ the original color $c_D(u, v)$, making $(u, a, v)$ a monochromatic path of color
$c_D(u, v)$. -/
def subdivideMonochromatic (Dc : HColoredDigraph V C) (Λ : Set (V × V)) :
    HColoredDigraph (V ⊕ ↥(Λ ∩ Dc.digraph.arcSet)) C where
  digraph := subdivideArcs Dc.digraph Λ
  color x y :=
    match x, y with
    | .inl u, .inl v => Dc.color u v
    | .inl _, .inr e => Dc.color e.1.1 e.1.2
    | .inr e, .inl _ => Dc.color e.1.1 e.1.2
    | .inr e, .inr _ => Dc.color e.1.1 e.1.2

@[simp]
theorem subdivideMonochromatic_digraph (Dc : HColoredDigraph V C) (Λ : Set (V × V)) :
    (subdivideMonochromatic Dc Λ).digraph = subdivideArcs Dc.digraph Λ := by rfl

@[simp]
theorem subdivideMonochromatic_color_inl_inl (Dc : HColoredDigraph V C) (Λ : Set (V × V))
    (u v : V) :
    (subdivideMonochromatic Dc Λ).color (.inl u) (.inl v) = Dc.color u v := by rfl

@[simp]
theorem subdivideMonochromatic_color_inl_inr (Dc : HColoredDigraph V C) (Λ : Set (V × V))
    (u : V) (e : ↥(Λ ∩ Dc.digraph.arcSet)) :
    (subdivideMonochromatic Dc Λ).color (.inl u) (.inr e) = Dc.color e.1.1 e.1.2 := by rfl

@[simp]
theorem subdivideMonochromatic_color_inr_inl (Dc : HColoredDigraph V C) (Λ : Set (V × V))
    (e : ↥(Λ ∩ Dc.digraph.arcSet)) (v : V) :
    (subdivideMonochromatic Dc Λ).color (.inr e) (.inl v) = Dc.color e.1.1 e.1.2 := by rfl

end HWalksAndKernels

/-! ### Section 2: Full and Partial $H$-Subdivisions $S_H(D)$, $R_H^G(D)$, $D_R$, and $\kappa^H$ -/

section PartialHSubdivision
variable {V C : Type*}

/-- The $H$-colored digraph $R_H^G(D)$ on vertex type $V(D) \oplus A(G)$. -/
def PartialHSubdivision.toHColoredDigraph {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) : HColoredDigraph R.Vertex C where
  digraph :=
    { Adj := fun x y ↦
        match x, y with
        | .inl u, .inl v => Dc.digraph.Adj u v ∧ ¬ R.subdigraph.Adj u v
        | .inl u, .inr e => u = e.1.1
        | .inr e, .inl v => v = e.1.2
        | .inr _, .inr _ => False }
  color x y :=
    match x, y with
    | .inl u, .inl v => Dc.color u v
    | .inl _, .inr e => R.firstColor e
    | .inr e, .inl _ => R.secondColor e
    | .inr e, .inr _ => R.firstColor e

@[simp, grind =]
theorem PartialHSubdivision.adj_inl_inl {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (u v : V) :
    R.toHColoredDigraph.digraph.Adj (.inl u) (.inl v) ↔
      Dc.digraph.Adj u v ∧ ¬ R.subdigraph.Adj u v := by rfl

@[simp, grind =]
theorem PartialHSubdivision.adj_inl_inr {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (u : V) (e : ↥R.subdigraph.arcSet) :
    R.toHColoredDigraph.digraph.Adj (.inl u) (.inr e) ↔ u = e.1.1 := by rfl

@[simp, grind =]
theorem PartialHSubdivision.adj_inr_inl {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (e : ↥R.subdigraph.arcSet) (v : V) :
    R.toHColoredDigraph.digraph.Adj (.inr e) (.inl v) ↔ v = e.1.2 := by rfl

@[simp]
theorem PartialHSubdivision.adj_inr_inr {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (e₁ e₂ : ↥R.subdigraph.arcSet) :
    ¬ R.toHColoredDigraph.digraph.Adj (.inr e₁) (.inr e₂) := id

@[simp]
theorem PartialHSubdivision.color_inl_inl {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (u v : V) :
    R.toHColoredDigraph.color (.inl u) (.inl v) = Dc.color u v := by rfl

@[simp]
theorem PartialHSubdivision.color_inl_inr {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (u : V) (e : ↥R.subdigraph.arcSet) :
    R.toHColoredDigraph.color (.inl u) (.inr e) = R.firstColor e := by rfl

@[simp]
theorem PartialHSubdivision.color_inr_inl {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (e : ↥R.subdigraph.arcSet) (v : V) :
    R.toHColoredDigraph.color (.inr e) (.inl v) = R.secondColor e := by rfl

/-- Viewing a full $H$-subdivision $S_H(D)$ as the partial $H$-subdivision $R_H^D(D)$ with
$G = D$. -/
abbrev FullHSubdivision.toPartialHSubdivision {H : Digraph C} {Dc : HColoredDigraph V C}
    (S : FullHSubdivision H Dc) : PartialHSubdivision H Dc where
  subdigraph := Dc.digraph
  subdigraph_le := le_rfl
  outDegree_zero_iff _ := .rfl
  firstColor := S.firstColor
  secondColor := S.secondColor
  adj_color := S.adj_color

/-- Underlying $H$-colored digraph $S_H(D)$ on $V(D) \oplus A(D)$. -/
abbrev FullHSubdivision.toHColoredDigraph {H : Digraph C} {Dc : HColoredDigraph V C}
    (S : FullHSubdivision H Dc) : HColoredDigraph (V ⊕ ↥Dc.digraph.arcSet) C :=
  S.toPartialHSubdivision.toHColoredDigraph

/-- The auxiliary digraph $D_R$ on $V(D_R) = A(G)$ whose arcs are distinct pairs $(a_i, a_j)$ with
$a_i \xrightarrow[R_H^G(D)]{H} a_j$. -/
def partialAuxDigraph {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) : Digraph ↥R.subdigraph.arcSet where
  Adj a₁ a₂ := a₁ ≠ a₂ ∧ HReach H R.toHColoredDigraph (.inr a₁) (.inr a₂)

theorem partialAuxDigraph_def {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (a₁ a₂ : ↥R.subdigraph.arcSet) :
    (partialAuxDigraph R).Adj a₁ a₂ =
      (a₁ ≠ a₂ ∧ HReach H R.toHColoredDigraph (.inr a₁) (.inr a₂)) := by rfl

@[simp, grind =]
theorem partialAuxDigraph_adj {H : Digraph C} {Dc : HColoredDigraph V C}
    (R : PartialHSubdivision H Dc) (a₁ a₂ : ↥R.subdigraph.arcSet) :
    (partialAuxDigraph R).Adj a₁ a₂ ↔
      a₁ ≠ a₂ ∧ HReach H R.toHColoredDigraph (.inr a₁) (.inr a₂) := by rfl

/-- An arc subset $\Lambda \subseteq A(D)$ **admits an $H$-subdivision with an $H$-kernel** if
there exist colors $c_1(e), c_2(e) \in V(H)$ with $(c_1(e), c_2(e)) \in A(H)$ for each subdivided
arc $e \in \Lambda \cap A(D)$ (making $(u, e, v)$ an $H$-walk) such that the resulting $H$-colored
partial subdivision admits an $H$-kernel by walks. -/
def AdmitsHKernelSubdivision (H : Digraph C) (Dc : HColoredDigraph V C)
    (Λ : Set (V × V)) : Prop :=
  ∃ (c₁ c₂ : ↥(Λ ∩ Dc.digraph.arcSet) → C),
    (∀ e : ↥(Λ ∩ Dc.digraph.arcSet), H.Adj (c₁ e) (c₂ e)) ∧
    HasHKernel H
      { digraph := subdivideArcs Dc.digraph Λ
        color := fun x y ↦
          match x, y with
          | .inl u, .inl v => Dc.color u v
          | .inl _, .inr e => c₁ e
          | .inr e, .inl _ => c₂ e
          | .inr e, .inr _ => c₁ e }

theorem admitsHKernelSubdivision_def (H : Digraph C) (Dc : HColoredDigraph V C)
    (Λ : Set (V × V)) :
    AdmitsHKernelSubdivision H Dc Λ =
      ∃ (c₁ c₂ : ↥(Λ ∩ Dc.digraph.arcSet) → C),
        (∀ e : ↥(Λ ∩ Dc.digraph.arcSet), H.Adj (c₁ e) (c₂ e)) ∧
        HasHKernel H
          { digraph := subdivideArcs Dc.digraph Λ
            color := fun x y ↦
              match x, y with
              | .inl u, .inl v => Dc.color u v
              | .inl _, .inr e => c₁ e
              | .inr e, .inl _ => c₂ e
              | .inr e, .inr _ => c₁ e } := by rfl

/-- The extended **$H$-kernel subdivision number** $\kappa^H(D) \in \mathbb{N} \cup \{\infty\}$
of an arbitrary (possibly infinite) $H$-colored digraph `Dc`. -/
noncomputable def ehKernelSubdivisionNumber (H : Digraph C) (Dc : HColoredDigraph V C) : ℕ∞ :=
  ⨅ Λ ∈ {Λ : Set (V × V) |
      (∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2) ∧ AdmitsHKernelSubdivision H Dc Λ},
    Λ.encard

theorem ehKernelSubdivisionNumber_def (H : Digraph C) (Dc : HColoredDigraph V C) :
    ehKernelSubdivisionNumber H Dc =
      ⨅ Λ ∈ {Λ : Set (V × V) |
          (∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2) ∧ AdmitsHKernelSubdivision H Dc Λ},
        Λ.encard := by rfl

/-- Upper bound witness lemma for $\kappa^H(D)$ in `ℕ∞` for arbitrary (possibly infinite)
$H$-colored digraphs. -/
theorem ehKernelSubdivisionNumber_le_encard {H : Digraph C} {Dc : HColoredDigraph V C}
    {Λ : Set (V × V)} (hΛ : ∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2)
    (hK : AdmitsHKernelSubdivision H Dc Λ) :
    ehKernelSubdivisionNumber H Dc ≤ Λ.encard :=
  iInf₂_le Λ ⟨hΛ, hK⟩

/-- The **$H$-kernel subdivision number** $\kappa^H(D)$ of a finite $H$-colored digraph `Dc`: the
smallest cardinality of a finite arc subset $\Lambda \subseteq A(D)$ admitting an $H$-subdivision
with an $H$-kernel by walks. -/
noncomputable def hKernelSubdivisionNumber (H : Digraph C) (Dc : HColoredDigraph V C) : ℕ :=
  sInf {k : ℕ | ∃ Λ : Finset (V × V), (∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2) ∧
    Λ.card = k ∧ AdmitsHKernelSubdivision H Dc (Λ : Set (V × V))}

theorem hKernelSubdivisionNumber_def (H : Digraph C) (Dc : HColoredDigraph V C) :
    hKernelSubdivisionNumber H Dc =
      sInf {k : ℕ | ∃ Λ : Finset (V × V), (∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2) ∧
        Λ.card = k ∧ AdmitsHKernelSubdivision H Dc (Λ : Set (V × V))} := by rfl

/-- Upper bound witness lemma for $\kappa^H(D)$: whenever $\Lambda \subseteq A(D)$ admits an
$H$-subdivision with an $H$-kernel by walks, $\kappa^H(D) \le |\Lambda|$. -/
theorem hKernelSubdivisionNumber_le_card {H : Digraph C} {Dc : HColoredDigraph V C}
    {Λ : Finset (V × V)} (hΛ : ∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2)
    (hK : AdmitsHKernelSubdivision H Dc (Λ : Set (V × V))) :
    hKernelSubdivisionNumber H Dc ≤ Λ.card :=
  Nat.sInf_le ⟨Λ, hΛ, rfl, hK⟩

/-- In the monochromatic regime $H = \Delta_C$, if `subdivideMonochromatic Dc Λ` (which keeps the
original color $c_D(e)$ on both halves of each subdivided arc $e \in \Lambda$) has an $H$-kernel,
then `AdmitsHKernelSubdivision (monochromaticColorDigraph C) Dc Λ` holds. -/
theorem admitsHKernelSubdivision_of_subdivideMonochromatic
    {Dc : HColoredDigraph V C} {Λ : Set (V × V)}
    (hK : HasHKernel (monochromaticColorDigraph C) (subdivideMonochromatic Dc Λ)) :
    AdmitsHKernelSubdivision (monochromaticColorDigraph C) Dc Λ :=
  admitsHKernelSubdivision_def _ _ _ ▸
    ⟨fun e ↦ Dc.color e.1.1 e.1.2, fun e ↦ Dc.color e.1.1 e.1.2, fun _ ↦ rfl, hK⟩

/-- Color-preserving monochromatic subdivision number $\kappa_{\mathrm{mono}}(D)$: minimum
cardinality of a finite $\Lambda \subseteq A(D)$ such that `subdivideMonochromatic Dc Λ` has a
kernel by monochromatic paths ($Kmp$). -/
noncomputable def monochromaticSubdivisionNumber (Dc : HColoredDigraph V C) : ℕ :=
  sInf {k : ℕ | ∃ Λ : Finset (V × V), (∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2) ∧
    Λ.card = k ∧ HasHKernel (monochromaticColorDigraph C)
      (subdivideMonochromatic Dc (Λ : Set (V × V)))}

theorem monochromaticSubdivisionNumber_def (Dc : HColoredDigraph V C) :
    monochromaticSubdivisionNumber Dc =
      sInf {k : ℕ | ∃ Λ : Finset (V × V), (∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2) ∧
        Λ.card = k ∧ HasHKernel (monochromaticColorDigraph C)
          (subdivideMonochromatic Dc (Λ : Set (V × V)))} := by rfl

/-! ### Section 3: General Finite Feedback-Arc-Set $Kmp$ Theorem -/

private lemma hReach_subdivideMonochromatic_trans_inr {Dc : HColoredDigraph V C}
    {Λ : Set (V × V)} {x z : V ⊕ ↥(Λ ∩ Dc.digraph.arcSet)} {m : ↥(Λ ∩ Dc.digraph.arcSet)}
    (h₁ : HReach (monochromaticColorDigraph C) (subdivideMonochromatic Dc Λ) x (.inr m))
    (h₂ : HReach (monochromaticColorDigraph C) (subdivideMonochromatic Dc Λ) (.inr m) z) :
    HReach (monochromaticColorDigraph C) (subdivideMonochromatic Dc Λ) x z := by
  obtain ⟨c₁, htr₁⟩ := hReach_monochromatic_iff.mp h₁
  obtain ⟨c₂, htr₂⟩ := hReach_monochromatic_iff.mp h₂
  have hc₁ : c₁ = Dc.color m.1.1 m.1.2 := by
    obtain ⟨p, _, hp⟩ := TransGen.tail'_iff.mp htr₁
    rcases p with u | e
    · exact hp.2.symm
    · exact (subdivideArcs_adj_inr_inr _ _ e m hp.1).elim
  have hc₂ : c₂ = Dc.color m.1.1 m.1.2 := by
    obtain ⟨q, hq, _⟩ := TransGen.head'_iff.mp htr₂
    rcases q with v | f
    · exact hq.2.symm
    · exact (subdivideArcs_adj_inr_inr _ _ m f hq.1).elim
  subst hc₁
  have hc_eq : c₂ = Dc.color m.1.1 m.1.2 := hc₂
  subst hc_eq
  exact hReach_monochromatic_iff.mpr ⟨_, htr₁.trans htr₂⟩

private lemma hReach_subdivideMonochromatic_inl_inl_cases {Dc : HColoredDigraph V C}
    {Λ : Set (V × V)} {u v : V}
    (hreach : HReach (monochromaticColorDigraph C)
      (subdivideMonochromatic Dc Λ) (.inl u) (.inl v)) :
    HReach (monochromaticColorDigraph C)
      ⟨Dc.digraph \ Digraph.ofArcSet Λ, Dc.color⟩ u v ∨
      ∃ m : ↥(Λ ∩ Dc.digraph.arcSet),
        HReach (monochromaticColorDigraph C) (subdivideMonochromatic Dc Λ) (.inl u) (.inr m) ∧
        HReach (monochromaticColorDigraph C) (subdivideMonochromatic Dc Λ) (.inr m) (.inl v) := by
  obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hreach
  have haux : ∀ {x y : V ⊕ ↥(Λ ∩ Dc.digraph.arcSet)},
      TransGen (fun p q ↦ (subdivideMonochromatic Dc Λ).digraph.Adj p q ∧
        (subdivideMonochromatic Dc Λ).color p q = c) x y →
      ∀ u' v' : V, x = .inl u' → y = .inl v' →
        TransGen (fun p q ↦ (Dc.digraph \ Digraph.ofArcSet Λ).Adj p q ∧ Dc.color p q = c)
          u' v' ∨
        ∃ m : ↥(Λ ∩ Dc.digraph.arcSet),
          TransGen (fun p q ↦ (subdivideMonochromatic Dc Λ).digraph.Adj p q ∧
            (subdivideMonochromatic Dc Λ).color p q = c) (.inl u') (.inr m) ∧
          TransGen (fun p q ↦ (subdivideMonochromatic Dc Λ).digraph.Adj p q ∧
            (subdivideMonochromatic Dc Λ).color p q = c) (.inr m) (.inl v') := by
    intro x y h
    induction h with
    | @single z hxz =>
      intro u' v' hx hz
      subst hx hz
      have hadj : Dc.digraph.Adj u' v' ∧ (u', v') ∉ Λ := by
        simpa [subdivideMonochromatic_digraph] using hxz.1
      exact Or.inl (.single ⟨⟨hadj.1, fun hm ↦ hadj.2 (by rwa [Digraph.ofArcSet_adj] at hm)⟩,
        hxz.2⟩)
    | @tail z w hxz hzw ih =>
      intro u' v' hx hw
      subst hx hw
      rcases z with y' | m
      · have hadj : Dc.digraph.Adj y' v' ∧ (y', v') ∉ Λ := by
          simpa [subdivideMonochromatic_digraph] using hzw.1
        have hstep : (Dc.digraph \ Digraph.ofArcSet Λ).Adj y' v' ∧ Dc.color y' v' = c :=
          ⟨⟨hadj.1, fun hm ↦ hadj.2 (by rwa [Digraph.ofArcSet_adj] at hm)⟩, hzw.2⟩
        rcases ih u' y' rfl rfl with hd₀ | ⟨m, h₁, h₂⟩
        · exact Or.inl (hd₀.tail hstep)
        · exact Or.inr ⟨m, h₁, h₂.tail hzw⟩
      · exact Or.inr ⟨m, hxz, .single hzw⟩
  rcases haux htr u v rfl rfl with hd₀ | ⟨m, h₁, h₂⟩
  · exact Or.inl (hReach_monochromatic_iff.mpr ⟨c, hd₀⟩)
  · exact Or.inr ⟨m, hReach_monochromatic_iff.mpr ⟨c, h₁⟩,
      hReach_monochromatic_iff.mpr ⟨c, h₂⟩⟩

private lemma hReach_lift_sdiff_to_subdivideMonochromatic {Dc : HColoredDigraph V C}
    {Λ : Set (V × V)} {u v : V}
    (hreach : HReach (monochromaticColorDigraph C)
      ⟨Dc.digraph \ Digraph.ofArcSet Λ, Dc.color⟩ u v) :
    HReach (monochromaticColorDigraph C)
      (subdivideMonochromatic Dc Λ) (.inl u) (.inl v) := by
  obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hreach
  clear hreach
  refine hReach_monochromatic_iff.mpr ⟨c, ?_⟩
  induction htr with
  | @single y hxy =>
    refine .single ⟨?_, hxy.2⟩
    rw [subdivideMonochromatic_digraph, subdivideArcs_adj_inl_inl]
    exact ⟨hxy.1.1, fun h ↦ hxy.1.2 (by rwa [Digraph.ofArcSet_adj])⟩
  | @tail y z _ hyz ih =>
    refine ih.tail ⟨?_, hyz.2⟩
    rw [subdivideMonochromatic_digraph, subdivideArcs_adj_inl_inl]
    exact ⟨hyz.1.1, fun h ↦ hyz.1.2 (by rwa [Digraph.ofArcSet_adj])⟩

/-- **General finite feedback-arc-set $Kmp$ theorem**: if `Dc` is a finite $m$-colored digraph and
$\Lambda$ is a set of arcs whose removal makes `Dc.digraph` acyclic (`(Dc.digraph \ Λ).IsAcyclic`),
then subdividing $\Lambda$ (preserving arc colors) always yields a digraph with a kernel by
monochromatic paths ($Kmp$). -/
theorem hasHKernel_subdivideMonochromatic_of_isAcyclic_sdiff [Finite V]
    {Dc : HColoredDigraph V C} {Λ : Set (V × V)}
    (hacyc : (Dc.digraph \ Digraph.ofArcSet Λ).IsAcyclic) :
    HasHKernel (monochromaticColorDigraph C) (subdivideMonochromatic Dc Λ) := by
  classical
  set Sub := subdivideMonochromatic Dc Λ
  let M := ↥(Λ ∩ Dc.digraph.arcSet)
  let DM : Digraph M :=
    ⟨fun m₁ m₂ ↦ m₁ ≠ m₂ ∧ HReach (monochromaticColorDigraph C) Sub (.inr m₁) (.inr m₂)⟩
  have hDM_loop : DM.IsLoopless := fun m hm ↦ hm.1 rfl
  have hDM_qt : ∀ ⦃m₁ m₂ m₃ : M⦄, m₁ ≠ m₃ → DM.Adj m₁ m₂ → DM.Adj m₂ m₃ → DM.Adj m₁ m₃ :=
    fun _ _ _ hne h₁₂ h₂₃ ↦ ⟨hne, hReach_subdivideMonochromatic_trans_inr h₁₂.2 h₂₃.2⟩
  obtain ⟨N₁, hN₁⟩ := hasKernel_iff.mp (HasKernel.of_quasiTrans hDM_loop hDM_qt)
  obtain ⟨hN₁_ind, hN₁_abs⟩ := DM.isKernelSet_iff_sdiff.mp hN₁
  let X : Set V := {u : V | ∃ m ∈ N₁, HReach (monochromaticColorDigraph C) Sub (.inl u) (.inr m)}
  have hmem_X_of_inr : ∀ {u : V} (m : M),
      HReach (monochromaticColorDigraph C) Sub (.inl u) (.inr m) → u ∈ X := by
    intro u m hum
    by_cases hmN₁ : m ∈ N₁
    · exact ⟨m, hmN₁, hum⟩
    · obtain ⟨m', hm', hadj⟩ := hN₁_abs m hmN₁
      exact ⟨m', hm', hReach_subdivideMonochromatic_trans_inr hum hadj.2⟩
  let Dc₀ : HColoredDigraph V C := ⟨Dc.digraph \ Digraph.ofArcSet Λ, Dc.color⟩
  let R₀ : Digraph V := ⟨fun u v ↦ HReach (monochromaticColorDigraph C) Dc₀ u v⟩
  have hR₀_acyc : R₀.IsAcyclic := by
    intro v hvv
    have hsub : ∀ {x y : V}, R₀.Adj x y →
        TransGen (Dc.digraph \ Digraph.ofArcSet Λ).Adj x y := by
      intro x y hR
      obtain ⟨c, htr⟩ := hReach_monochromatic_iff.mp hR
      clear hR
      induction htr with
      | single h => exact .single h.1
      | @tail _ _ _ h ih => exact ih.tail h.1
    have htr_sub : ∀ {x y : V}, TransGen R₀.Adj x y →
        TransGen (Dc.digraph \ Digraph.ofArcSet Λ).Adj x y := by
      intro x y h
      induction h with
      | single hxy => exact hsub hxy
      | tail _ hyz ih => exact ih.trans (hsub hyz)
    exact hacyc v (htr_sub hvv)
  obtain ⟨K₀, hK₀⟩ := hasKernel_iff.mp (HasKernel.of_isAcyclic (hR₀_acyc.induce Xᶜ))
  obtain ⟨hK₀_ind, hK₀_abs⟩ := (R₀.induce Xᶜ).isKernelSet_iff_sdiff.mp hK₀
  let K₁ : Set V := Subtype.val '' K₀
  have hK₁_notX : ∀ u ∈ K₁, u ∉ X := by
    rintro _ ⟨u', _, rfl⟩
    exact u'.2
  let N₂ : Set M := {m : M | m ∈ N₁ ∧
    ∃ w ∈ K₁, HReach (monochromaticColorDigraph C) Sub (.inr m) (.inl w)}
  let K : Set (V ⊕ M) := (Sum.inl '' K₁) ∪ (Sum.inr '' (N₁ \ N₂))
  refine hasHKernel_iff.mpr ⟨K, isHKernel_iff.mpr
    ⟨isHIndependent_iff.mpr ?_, isHAbsorbent_iff.mpr ?_⟩⟩
  · rintro _ _ (⟨u, hu, rfl⟩ | ⟨m₁, hm₁, rfl⟩) (⟨v, hv, rfl⟩ | ⟨m₂, hm₂, rfl⟩) hne hreach
    · rcases hReach_subdivideMonochromatic_inl_inl_cases hreach with hd₀ | ⟨m, hum, _⟩
      · obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨v', hv', rfl⟩ := hv
        exact (R₀.induce Xᶜ).isIndepSet_iff.mp hK₀_ind hu' hv' (Digraph.induce_adj.mpr hd₀)
      · exact hK₁_notX u hu (hmem_X_of_inr m hum)
    · exact hK₁_notX u hu ⟨m₂, hm₂.1, hreach⟩
    · exact hm₁.2 ⟨hm₁.1, v, hv, hreach⟩
    · have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (congrArg Sum.inr h)
      exact DM.isIndepSet_iff.mp hN₁_ind hm₁.1 hm₂.1 ⟨hm_ne, hreach⟩
  · rintro (u | m) hx
    · by_cases huX : u ∈ X
      · obtain ⟨m, hmN₁, hum⟩ := huX
        by_cases hmN₂ : m ∈ N₂
        · obtain ⟨_, w, hw, hmw⟩ := hmN₂
          exact ⟨.inl w, Or.inl ⟨w, hw, rfl⟩, hReach_subdivideMonochromatic_trans_inr hum hmw⟩
        · exact ⟨.inr m, Or.inr ⟨m, ⟨hmN₁, hmN₂⟩, rfl⟩, hum⟩
      · have huK₀ : (⟨u, huX⟩ : ↥Xᶜ) ∉ K₀ :=
          fun h ↦ hx (Or.inl ⟨u, ⟨⟨u, huX⟩, h, rfl⟩, rfl⟩)
        obtain ⟨s, hs, hadj⟩ := hK₀_abs ⟨u, huX⟩ huK₀
        exact ⟨.inl s.1, Or.inl ⟨s.1, ⟨s, hs, rfl⟩, rfl⟩,
          hReach_lift_sdiff_to_subdivideMonochromatic (Digraph.induce_adj.mp hadj)⟩
    · by_cases hmN₁ : m ∈ N₁
      · have hmN₂ : m ∈ N₂ := by
          by_contra hnot
          exact hx (Or.inr ⟨m, ⟨hmN₁, hnot⟩, rfl⟩)
        obtain ⟨_, w, hw, hmw⟩ := hmN₂
        exact ⟨.inl w, Or.inl ⟨w, hw, rfl⟩, hmw⟩
      · obtain ⟨m', hm'N₁, hadj⟩ := hN₁_abs m hmN₁
        by_cases hm'N₂ : m' ∈ N₂
        · obtain ⟨_, w, hw, hm'w⟩ := hm'N₂
          exact ⟨.inl w, Or.inl ⟨w, hw, rfl⟩,
            hReach_subdivideMonochromatic_trans_inr hadj.2 hm'w⟩
        · exact ⟨.inr m', Or.inr ⟨m', ⟨hm'N₁, hm'N₂⟩, rfl⟩, hadj.2⟩

/-- Feedback-arc-set upper bound on $\kappa_{\mathrm{mono}}(D)$ and $\kappa^{\Delta_C}(D)$:
for any finite feedback arc set $\Lambda \subseteq A(D)$, both subdivision numbers are at most
$|\Lambda|$. -/
theorem hKernelSubdivisionNumber_le_card_of_isAcyclic_sdiff [Finite V]
    {Dc : HColoredDigraph V C} {Λ : Finset (V × V)}
    (hΛ : ∀ e ∈ Λ, Dc.digraph.Adj e.1 e.2)
    (hacyc : (Dc.digraph \ Digraph.ofArcSet (Λ : Set (V × V))).IsAcyclic) :
    monochromaticSubdivisionNumber Dc ≤ Λ.card ∧
      hKernelSubdivisionNumber (monochromaticColorDigraph C) Dc ≤ Λ.card := by
  have hK := hasHKernel_subdivideMonochromatic_of_isAcyclic_sdiff (Dc := Dc) hacyc
  have hmono : monochromaticSubdivisionNumber Dc ≤ Λ.card := by
    rw [monochromaticSubdivisionNumber_def]
    exact Nat.sInf_le ⟨Λ, hΛ, rfl, hK⟩
  have hadm := admitsHKernelSubdivision_of_subdivideMonochromatic hK
  exact ⟨hmono, hKernelSubdivisionNumber_le_card hΛ hadm⟩

/-- **Single-feedback-arc $Kmp$ theorem**: special case of
`hasHKernel_subdivideMonochromatic_of_isAcyclic_sdiff` for a single feedback arc `(b, a)`. -/
theorem hasHKernel_subdivide_singleton_of_isAcyclic_sdiff [Finite V]
    {Dc : HColoredDigraph V C} {b a : V}
    (hacyc : (Dc.digraph \ Digraph.ofArcSet {(b, a)}).IsAcyclic) :
    HasHKernel (monochromaticColorDigraph C) (subdivideMonochromatic Dc {(b, a)}) :=
  hasHKernel_subdivideMonochromatic_of_isAcyclic_sdiff hacyc

/-- Corollary of `hKernelSubdivisionNumber_le_card_of_isAcyclic_sdiff` for a single feedback arc
`(b, a)`. -/
theorem hKernelSubdivisionNumber_le_one_of_isAcyclic_sdiff [Finite V]
    {Dc : HColoredDigraph V C} {b a : V}
    (hba : Dc.digraph.Adj b a)
    (hacyc : (Dc.digraph \ Digraph.ofArcSet {(b, a)}).IsAcyclic) :
    monochromaticSubdivisionNumber Dc ≤ 1 ∧
      hKernelSubdivisionNumber (monochromaticColorDigraph C) Dc ≤ 1 := by
  classical
  have hacyc' : (Dc.digraph \
      Digraph.ofArcSet (({(b, a)} : Finset (V × V)) : Set (V × V))).IsAcyclic := by
    simpa using hacyc
  have h := hKernelSubdivisionNumber_le_card_of_isAcyclic_sdiff (Dc := Dc)
    (Λ := {(b, a)}) (fun _ hm ↦ (Finset.mem_singleton.mp hm) ▸ hba) hacyc'
  simpa using h

end PartialHSubdivision

end Papers.arxiv_2312_16651
