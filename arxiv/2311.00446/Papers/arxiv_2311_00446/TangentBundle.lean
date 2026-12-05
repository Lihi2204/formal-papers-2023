module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2311_00446.TableGeometry

/-!
# Tangent Bundle of the Hard Sphere Billiard Table (`arXiv:2311.00446v1`)

Formalizes Section 2.2 of Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `IsLink`, `IsChain`, `IsBinaryChain`: links, chains $\Gamma$, and binary chains $\Gamma_2$.
* `boundaryComponent`, `binaryBoundary`, `preCollisionalCone`, `tangentFiber`: boundary
  strata $\partial_\gamma\mathcal{Q}$ and $\partial_2\mathcal{Q}$, pre-collisional cones
  $\mathcal{V}_\gamma$, and tangent fibers $T_X\mathcal{Q}$.
* `tableTangentBundle`, `orderedTableTangentBundle`, `hardSphereTangentBundle`: tangent
  bundles $T\mathcal{Q}$, $T\mathcal{Q}_r$, and $T\mathcal{P}_r$.
* `liouvilleMeasure`, `orderedLiouvilleMeasure`, `hardSphereLiouvilleMeasure`: Liouville
  measures $\Lambda$, $\Lambda_{\mathcal{Q}_r}$, and $\Lambda_r$.

## Source correspondence

* Section 2.2, Eqs. (14)--(18): `IsLink`, `IsChain`,
  `IsBinaryChain`, `boundaryComponent`, `binaryBoundary`, `preCollisionalCone`, `tangentFiber`,
  `tableTangentBundle`, `liouvilleMeasure`.

## Formalization Notes

* None in this module (the compatibility of $T\mathcal{Q}_r$ with $T\mathcal{P}_r$ uses the
  repaired shift $S_{2r}$ from `TableGeometry`).
-/

namespace Papers.arxiv_2311_00446

open MeasureTheory

public section

/-- A link $L \subseteq \mathrm{Fin}\, N$ is a contiguous interval $[a, b]$ with $a < b$. -/
def IsLink (N : ℕ) (L : Finset (Fin N)) : Prop :=
  ∃ a b : Fin N, a < b ∧ L = Finset.Icc a b

theorem isLink_def (N : ℕ) (L : Finset (Fin N)) :
    IsLink N L = (∃ a b : Fin N, a < b ∧ L = Finset.Icc a b) := by
  rfl

theorem IsLink.two_le_card {N : ℕ} {L : Finset (Fin N)} (hL : IsLink N L) : 2 ≤ L.card := by
  rcases hL with ⟨a, b, hab, rfl⟩
  have hsub : ({a, b} : Finset (Fin N)) ⊆ Finset.Icc a b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab⟩
    · exact Finset.mem_Icc.mpr ⟨le_of_lt hab, le_rfl⟩
  have hcard : ({a, b} : Finset (Fin N)).card = 2 := Finset.card_pair (ne_of_lt hab)
  exact hcard ▸ Finset.card_le_card hsub

/-- A chain $\gamma \in \Gamma$ is a nonempty collection of pairwise disjoint links. -/
def IsChain (N : ℕ) (γ : Finset (Finset (Fin N))) : Prop :=
  γ.Nonempty ∧ (∀ L ∈ γ, IsLink N L) ∧ (γ : Set (Finset (Fin N))).PairwiseDisjoint id

theorem isChain_def (N : ℕ) (γ : Finset (Finset (Fin N))) :
    IsChain N γ =
      (γ.Nonempty ∧ (∀ L ∈ γ, IsLink N L) ∧ (γ : Set (Finset (Fin N))).PairwiseDisjoint id) := by
  rfl

/-- A binary chain $\gamma \in \Gamma_2$ is a chain of total length $2$ (a single adjacent pair). -/
def IsBinaryChain (N : ℕ) (γ : Finset (Finset (Fin N))) : Prop :=
  IsChain N γ ∧ (γ.biUnion id).card = 2

theorem isBinaryChain_def (N : ℕ) (γ : Finset (Finset (Fin N))) :
    IsBinaryChain N γ = (IsChain N γ ∧ (γ.biUnion id).card = 2) := by
  rfl

theorem isBinaryChain_iff {N : ℕ} {γ : Finset (Finset (Fin N))} :
    IsBinaryChain N γ ↔ ∃ i : Fin N, ∃ hi : i.1 + 1 < N, γ = {{i, ⟨i.1 + 1, hi⟩}} := by
  constructor
  · rintro ⟨⟨hne, hlinks, hdisj⟩, hcard⟩
    have hcard_eq_one : γ.card = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ γ.card := by
        have hpos : 0 < γ.card := Finset.card_pos.mpr hne
        omega
      obtain ⟨L₁, hL₁, L₂, hL₂, hLne⟩ := Finset.one_lt_card.mp hge2
      have hdisj12 : Disjoint L₁ L₂ := hdisj hL₁ hL₂ hLne
      have hsub : L₁ ∪ L₂ ⊆ γ.biUnion id := by
        intro x hx
        rw [Finset.mem_biUnion]
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact ⟨L₁, hL₁, hx1⟩
        · exact ⟨L₂, hL₂, hx2⟩
      have hc1 := (hlinks L₁ hL₁).two_le_card
      have hc2 := (hlinks L₂ hL₂).two_le_card
      have hcu : (L₁ ∪ L₂).card = L₁.card + L₂.card := Finset.card_union_of_disjoint hdisj12
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨L, rfl⟩ := Finset.card_eq_one.mp hcard_eq_one
    have hL : IsLink N L := hlinks L (Finset.mem_singleton_self L)
    rcases hL with ⟨a, b, hab, rfl⟩
    have hcardL : (Finset.Icc a b).card = 2 := by simpa using hcard
    have hb_lt : b.1 < N := b.2
    have ha_lt_b : a.1 < b.1 := hab
    have ha1 : a.1 + 1 < N := by omega
    have hb : b.1 = a.1 + 1 := by
      by_contra hne
      have hgt : a.1 + 1 < b.1 := by omega
      let m : Fin N := ⟨a.1 + 1, ha1⟩
      have hsub3 : ({a, m, b} : Finset (Fin N)) ⊆ Finset.Icc a b := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab⟩
        · exact Finset.mem_Icc.mpr ⟨Nat.le_succ a.1, Nat.le_of_lt hgt⟩
        · exact Finset.mem_Icc.mpr ⟨le_of_lt hab, le_rfl⟩
      have ham : a ≠ m := Fin.ne_of_lt (Nat.lt_succ_self a.1)
      have hmb : m ≠ b := Fin.ne_of_lt hgt
      have hab' : a ≠ b := Fin.ne_of_lt hab
      have h3 : ({a, m, b} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hmb]
        simp [ham, hab']
      have hle := Finset.card_le_card hsub3
      omega
    have hbeq : b = ⟨a.1 + 1, ha1⟩ := Fin.ext hb
    subst hbeq
    have hIcc : Finset.Icc a ⟨a.1 + 1, ha1⟩ = {a, ⟨a.1 + 1, ha1⟩} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    exact ⟨a, ha1, by rw [hIcc]⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
    · intro L hL
      rw [Finset.mem_singleton] at hL
      subst hL
      refine ⟨i, ⟨i.1 + 1, hi⟩, Nat.lt_succ_self i.1, ?_⟩
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    · rw [Finset.coe_singleton]
      exact Set.pairwiseDisjoint_singleton _ _
    · have hbi : ({({i, ⟨i.1 + 1, hi⟩} : Finset (Fin N))} :
          Finset (Finset (Fin N))).biUnion id = {i, ⟨i.1 + 1, hi⟩} := by
        ext x
        simp
      rw [hbi]
      exact Finset.card_pair (Fin.ne_of_lt (Nat.lt_succ_self i.1))

/-- The boundary component $\partial_\gamma \mathcal{Q} \subset \partial\mathcal{Q}$ indexed by a
chain $\gamma$. -/
def boundaryComponent (N : ℕ) (γ : Finset (Finset (Fin N))) : Set (ConfigSpace N) :=
  {X ∈ tableBoundary N | ∀ L ∈ γ, ∀ i ∈ L, ∀ j ∈ L, X i = X j}

@[simp]
theorem mem_boundaryComponent_iff {N : ℕ} {γ : Finset (Finset (Fin N))} {X : ConfigSpace N} :
    X ∈ boundaryComponent N γ ↔
      X ∈ tableBoundary N ∧ ∀ L ∈ γ, ∀ i ∈ L, ∀ j ∈ L, X i = X j := by
  rfl

/-- The binary boundary component $\partial_2 \mathcal{Q} = \bigcup_{\gamma \in \Gamma_2}
\partial_\gamma \mathcal{Q}$. -/
def binaryBoundary (N : ℕ) : Set (ConfigSpace N) :=
  ⋃ (γ : Finset (Finset (Fin N))) (_ : IsBinaryChain N γ), boundaryComponent N γ

@[simp]
theorem mem_binaryBoundary_iff {N : ℕ} {X : ConfigSpace N} :
    X ∈ binaryBoundary N ↔
      ∃ γ : Finset (Finset (Fin N)), IsBinaryChain N γ ∧ X ∈ boundaryComponent N γ := by
  simp only [binaryBoundary, Set.mem_iUnion, exists_prop]

/-- The pre-collisional velocity cone $\mathcal{V}_\gamma \subset \mathbb{R}^N$. -/
def preCollisionalCone (N : ℕ) (γ : Finset (Finset (Fin N))) : Set (ConfigSpace N) :=
  {V : ConfigSpace N | ∀ L ∈ γ, ∀ i : Fin N, ∀ hi : i.1 + 1 < N,
    i ∈ L → ⟨i.1 + 1, hi⟩ ∈ L → 0 ≤ V i - V ⟨i.1 + 1, hi⟩}

@[simp]
theorem mem_preCollisionalCone_iff {N : ℕ} {γ : Finset (Finset (Fin N))} {V : ConfigSpace N} :
    V ∈ preCollisionalCone N γ ↔
      ∀ L ∈ γ, ∀ i : Fin N, ∀ hi : i.1 + 1 < N,
        i ∈ L → ⟨i.1 + 1, hi⟩ ∈ L → 0 ≤ V i - V ⟨i.1 + 1, hi⟩ := by
  rfl

/-- The tangent fiber $T_X \mathcal{Q} \subset \mathbb{R}^N$ at $X \in \mathcal{Q}$ (and
$\varnothing$ off $\mathcal{Q}$). -/
noncomputable def tangentFiber (N : ℕ) (X : ConfigSpace N) : Set (ConfigSpace N) := by
  classical
  exact if X ∈ fundamentalTable N then
    {V : ConfigSpace N | ∀ i : Fin N, ∀ hi : i.1 + 1 < N,
      X i = X ⟨i.1 + 1, hi⟩ → 0 ≤ V i - V ⟨i.1 + 1, hi⟩}
  else ∅

theorem tangentFiber_of_mem_interior {N : ℕ} {X : ConfigSpace N}
    (hX : X ∈ interior (fundamentalTable N)) :
    tangentFiber N X = Set.univ := by
  have hQ : X ∈ fundamentalTable N := interior_subset hX
  rw [interior_fundamentalTable] at hX
  ext V
  simp only [tangentFiber, hQ, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro i hi heq
  exact absurd heq (ne_of_lt (hX (Nat.lt_succ_self i.1)))

@[simp]
theorem mem_tangentFiber_iff {N : ℕ} {X V : ConfigSpace N} :
    V ∈ tangentFiber N X ↔
      X ∈ fundamentalTable N ∧
        ∀ i : Fin N, ∀ hi : i.1 + 1 < N, X i = X ⟨i.1 + 1, hi⟩ → 0 ≤ V i - V ⟨i.1 + 1, hi⟩ := by
  by_cases hX : X ∈ fundamentalTable N
  · simp [tangentFiber, hX]
  · simp [tangentFiber, hX]

theorem tangentFiber_eq_iInter_preCollisionalCone {N : ℕ} {X : ConfigSpace N}
    (hX : X ∈ tableBoundary N) :
    tangentFiber N X =
      ⋂ (γ : Finset (Finset (Fin N))) (_ : IsChain N γ ∧ X ∈ boundaryComponent N γ),
        preCollisionalCone N γ := by
  ext V
  simp only [mem_tangentFiber_iff, Set.mem_iInter, mem_preCollisionalCone_iff]
  constructor
  · rintro ⟨_, hV⟩ γ ⟨_, hbd⟩ L hL i hi hiL hi1L
    exact hV i hi (hbd.2 L hL i hiL ⟨i.1 + 1, hi⟩ hi1L)
  · intro h
    refine ⟨tableBoundary_subset_fundamentalTable N hX, fun i hi heq => ?_⟩
    let pair : Finset (Fin N) := {i, ⟨i.1 + 1, hi⟩}
    let γ : Finset (Finset (Fin N)) := {pair}
    have hbin : IsBinaryChain N γ := isBinaryChain_iff.mpr ⟨i, hi, rfl⟩
    have hbd : X ∈ boundaryComponent N γ := by
      refine ⟨hX, fun L hL a ha b hb => ?_⟩
      rw [Finset.mem_singleton] at hL
      subst hL
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | exact heq | exact heq.symm
    have hcone := h γ ⟨hbin.1, hbd⟩
    exact hcone pair (Finset.mem_singleton_self pair) i hi
      (Finset.mem_insert_self i _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- The tangent bundle $T\mathcal{Q} = \bigsqcup_{X \in \mathcal{Q}} T_X \mathcal{Q} \subset
\mathbb{R}^N \times \mathbb{R}^N$. -/
def tableTangentBundle (N : ℕ) : Set (ConfigSpace N × ConfigSpace N) :=
  {Z : ConfigSpace N × ConfigSpace N | Z.1 ∈ fundamentalTable N ∧ Z.2 ∈ tangentFiber N Z.1}

@[simp]
theorem mem_tableTangentBundle_iff {N : ℕ} {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ tableTangentBundle N ↔ Z.1 ∈ fundamentalTable N ∧ Z.2 ∈ tangentFiber N Z.1 := by
  rfl

/-- The tangent bundle $T\mathcal{Q}_r \subset \mathbb{R}^N \times \mathbb{R}^N$ of the ordered
hard sphere table $\mathcal{Q}_r$. -/
def orderedTableTangentBundle (N : ℕ) (r : ℝ) : Set (ConfigSpace N × ConfigSpace N) :=
  {Z : ConfigSpace N × ConfigSpace N |
    Z.1 ∈ orderedHardSphereTable N r ∧ Z.2 ∈ tangentFiber N (shiftMap N (-(2 * r)) Z.1)}

@[simp]
theorem mem_orderedTableTangentBundle_iff {N : ℕ} {r : ℝ} {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ orderedTableTangentBundle N r ↔
      Z.1 ∈ orderedHardSphereTable N r ∧ Z.2 ∈ tangentFiber N (shiftMap N (-(2 * r)) Z.1) := by
  rfl

/-- The tangent bundle $T\mathcal{P}_r \subset \mathbb{R}^N \times \mathbb{R}^N$ of the hard sphere
table $\mathcal{P}_r$. -/
def hardSphereTangentBundle (N : ℕ) (r : ℝ) : Set (ConfigSpace N × ConfigSpace N) :=
  {Z : ConfigSpace N × ConfigSpace N | Z.1 ∈ hardSphereTable N r ∧
    ∀ i j : Fin N, i ≠ j → Z.1 i - Z.1 j = 2 * r → 0 ≤ Z.2 j - Z.2 i}

@[simp]
theorem mem_hardSphereTangentBundle_iff {N : ℕ} {r : ℝ} {Z : ConfigSpace N × ConfigSpace N} :
    Z ∈ hardSphereTangentBundle N r ↔
      Z.1 ∈ hardSphereTable N r ∧
        ∀ i j : Fin N, i ≠ j → Z.1 i - Z.1 j = 2 * r → 0 ≤ Z.2 j - Z.2 i := by
  rfl

/-- Compatibility of $T\mathcal{Q}_r$ with $T\mathcal{P}_r$ for $r > 0$. -/
theorem orderedTableTangentBundle_eq_inter {N : ℕ} {r : ℝ} (hr : 0 < r) :
    orderedTableTangentBundle N r =
      hardSphereTangentBundle N r ∩ {Z | Z.1 ∈ orderedHardSphereTable N r} := by
  ext ⟨X, V⟩
  simp only [mem_orderedTableTangentBundle_iff, Set.mem_inter_iff, mem_hardSphereTangentBundle_iff,
    Set.mem_ofPred_eq, mem_tangentFiber_iff, shiftMap_apply]
  constructor
  · rintro ⟨hX, _, hV⟩
    have hXmon : Monotone fun i : Fin N => X i - 2 * ((i : ℕ) + 1 : ℝ) * r :=
      mem_orderedHardSphereTable_iff.mp hX
    refine ⟨⟨orderedHardSphereTable_subset_hardSphereTable (le_of_lt hr) hX,
        fun i j hij hgap => ?_⟩, hX⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmon := hXmon (le_of_lt hlt)
      have h1 : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by
        exact_mod_cast (hlt : (i : ℕ) + 1 ≤ (j : ℕ))
      nlinarith
    · have hjsucc : (j : ℕ) + 1 ≤ (i : ℕ) := hgt
      rcases eq_or_lt_of_le hjsucc with heq | hgt2
      · have hji : i = ⟨j.1 + 1, by omega⟩ := Fin.ext heq.symm
        rw [hji] at hgap ⊢
        have hYeq : X j + ((j : ℕ) + 1 : ℝ) * -(2 * r) =
            X ⟨j.1 + 1, by omega⟩ + ((j.1 + 1 : ℕ) + 1 : ℝ) * -(2 * r) := by
          simp only [Nat.cast_add, Nat.cast_one]
          linarith
        have := hV j (by omega) hYeq
        linarith
      · have hi1 : j.1 + 1 < N := by omega
        have hle1 : (⟨j.1 + 1, hi1⟩ : Fin N) ≤ i := Fin.le_def.mpr (Nat.le_of_lt hgt2)
        have hle2 : j ≤ (⟨j.1 + 1, hi1⟩ : Fin N) := Fin.le_def.mpr (Nat.le_succ j.1)
        have hmon := hXmon hle1
        have hstep := hXmon hle2
        have h1 : ((j.1 + 1 : ℕ) + 1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast hgt2
        have h2 : X ⟨j.1 + 1, hi1⟩ - 2 * ((j.1 + 1 : ℕ) + 1 : ℝ) * r ≤
            X i - 2 * ((i : ℕ) + 1 : ℝ) * r := hmon
        have h3 : X j - 2 * ((j : ℕ) + 1 : ℝ) * r ≤
            X ⟨j.1 + 1, hi1⟩ - 2 * ((j.1 + 1 : ℕ) + 1 : ℝ) * r := hstep
        simp only [Nat.cast_add, Nat.cast_one] at h1 h2 h3
        nlinarith
  · rintro ⟨⟨_, hV⟩, hX⟩
    refine ⟨hX, ?_, ?_⟩
    · rw [← shiftMap_two_mul_mem_orderedHardSphereTable_iff (r := r)]
      simpa only [shiftMap_add, add_neg_cancel, shiftMap_zero] using hX
    · intro i hi hYeq
      simp only [Nat.cast_add, Nat.cast_one] at hYeq
      have hgap : X ⟨i.1 + 1, hi⟩ - X i = 2 * r := by linarith
      exact hV ⟨i.1 + 1, hi⟩ i (Fin.ne_of_gt (Nat.lt_succ_self i.1)) hgap

/-- The Liouville measure $\Lambda := \mathscr{L} \mres T\mathcal{Q}$ on $T\mathcal{Q}$. -/
noncomputable def liouvilleMeasure (N : ℕ) : Measure (ConfigSpace N × ConfigSpace N) :=
  (volume.prod volume).restrict (tableTangentBundle N)

theorem liouvilleMeasure_def (N : ℕ) :
    liouvilleMeasure N = (volume.prod volume).restrict (tableTangentBundle N) := by
  rfl

/-- The Liouville measure $\Lambda_{\mathcal{Q}_r} := \mathscr{L} \mres T\mathcal{Q}_r$ on
$T\mathcal{Q}_r$. -/
noncomputable def orderedLiouvilleMeasure (N : ℕ) (r : ℝ) :
    Measure (ConfigSpace N × ConfigSpace N) :=
  (volume.prod volume).restrict (orderedTableTangentBundle N r)

theorem orderedLiouvilleMeasure_def (N : ℕ) (r : ℝ) :
    orderedLiouvilleMeasure N r =
      (volume.prod volume).restrict (orderedTableTangentBundle N r) := by
  rfl

/-- The Liouville measure $\Lambda_r := \mathscr{L} \mres T\mathcal{P}_r$ on $T\mathcal{P}_r$. -/
noncomputable def hardSphereLiouvilleMeasure (N : ℕ) (r : ℝ) :
    Measure (ConfigSpace N × ConfigSpace N) :=
  (volume.prod volume).restrict (hardSphereTangentBundle N r)

theorem hardSphereLiouvilleMeasure_def (N : ℕ) (r : ℝ) :
    hardSphereLiouvilleMeasure N r =
      (volume.prod volume).restrict (hardSphereTangentBundle N r) := by
  rfl

/-- The interior product $\mathcal{Q}^\circ \times \mathbb{R}^N$ sits inside $T\mathcal{Q}$. -/
theorem interior_prod_subset_tableTangentBundle (N : ℕ) :
    interior (fundamentalTable N) ×ˢ (Set.univ : Set (ConfigSpace N)) ⊆ tableTangentBundle N := by
  rintro ⟨X, V⟩ ⟨hX, _⟩
  refine ⟨interior_subset hX, ?_⟩
  rw [tangentFiber_of_mem_interior hX]
  exact Set.mem_univ V

/-- $T\mathcal{Q}$ is contained in $\mathcal{Q} \times \mathbb{R}^N$. -/
theorem tableTangentBundle_subset_prod (N : ℕ) :
    tableTangentBundle N ⊆ fundamentalTable N ×ˢ (Set.univ : Set (ConfigSpace N)) := by
  rintro ⟨X, V⟩ ⟨hX, _⟩
  exact ⟨hX, trivial⟩

end

end Papers.arxiv_2311_00446
