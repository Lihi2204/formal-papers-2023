module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Fractional colorings of
   partial t-trees with no large clique", arXiv:2302.09028, https://arxiv.org/abs/2302.09028,
   DOI: https://doi.org/10.1016/j.disc.2025.114495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_09028/README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Lebesgue
public import PaperLib.Combinatorics.GraphMinor.TTree

/-!
# Online Fractional Coloring Game and Small-Clique Padding (`arXiv:2302.09028`)

This module formalizes finite-step clique attachment on `Fin n`, the online red-blue coloring game
for $K_{\omega+1}$-free partial $t$-trees, and the small-clique padding lemma from Peter Bradshaw,
*Fractional colorings of partial $t$-trees with no large clique*
(`Fractional.tex`, `arXiv:2302.09028`).

## Main declarations

- **Finite-step clique attachment on `Fin n`**: `Papers.arxiv_2302_09028.optionFinEquiv`,
  `Papers.arxiv_2302_09028.attachFinCliqueGraph`,
  `Papers.arxiv_2302_09028.attachFinCliqueGraph_def`,
  `Papers.arxiv_2302_09028.attachFinCliqueGraph_mono`,
  `Papers.arxiv_2302_09028.attachCliqueGraphIso`,
  `Papers.arxiv_2302_09028.isTTree_attachFinCliqueGraph`,
  `Papers.arxiv_2302_09028.attachFinCliqueGraph_cliqueFree_iff`.
- **Online coloring game**: `Papers.arxiv_2302_09028.IsValidGamePosition`,
  `Papers.arxiv_2302_09028.isValidGamePosition_def`,
  `Papers.arxiv_2302_09028.isValidGamePosition_iff`,
  `Papers.arxiv_2302_09028.isValidGamePosition_attachFinCliqueGraph`,
  `Papers.arxiv_2302_09028.IsLegalBobMove`,
  `Papers.arxiv_2302_09028.isLegalBobMove_def`,
  `Papers.arxiv_2302_09028.isLegalBobMove_iff`,
  `Papers.arxiv_2302_09028.IsLegalAliceResponse`,
  `Papers.arxiv_2302_09028.isLegalAliceResponse_def`,
  `Papers.arxiv_2302_09028.isLegalAliceResponse_iff`,
  `Papers.arxiv_2302_09028.AliceWinsFrom`,
  `Papers.arxiv_2302_09028.AliceHasWinningStrategy`,
  `Papers.arxiv_2302_09028.AliceWinsFrom.mono_turn`,
  `Papers.arxiv_2302_09028.AliceWinsFrom.mono_colorSet`,
  `Papers.arxiv_2302_09028.AliceHasWinningStrategy.mono_turn`,
  `Papers.arxiv_2302_09028.AliceHasWinningStrategy.mono_colorSet`,
  `Papers.arxiv_2302_09028.AliceHasWinningStrategy.one_le_toReal_volume`,
  `Papers.arxiv_2302_09028.exists_nontrivial_onlineGame_step`.
- **Small-clique padding**: `Papers.arxiv_2302_09028.tTree_clique_subset_nClique`,
  `Papers.arxiv_2302_09028.aliceWinsFrom_of_smallClique`,
  `Papers.arxiv_2302_09028.cliqueNum_le_of_cliqueFree_succ`.

## Source correspondence

Corresponds to `Fractional.tex`:
- `\label{sec:game}` (`IsValidGamePosition`, `IsLegalBobMove`, `IsLegalAliceResponse`,
  `AliceWinsFrom`, `AliceHasWinningStrategy`)
- `\label{lem:small_clique}` (`tTree_clique_subset_nClique`, `aliceWinsFrom_of_smallClique`)

## Formalization Notes

None for the definitions and lemmas in this module.
-/

public section

namespace Papers.arxiv_2302_09028

open MeasureTheory

/-! ### 1. Finite-Step Clique Attachment on `Fin n` -/

section AttachFin

/-- Equivalence identifying `Option (Fin n)` with `Fin (n + 1)` by sending `none` to `Fin.last n`
and `some i` to `i.castSucc`. -/
def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun | none => Fin.last n | some i => i.castSucc
  invFun := Fin.lastCases none some
  left_inv | none => by simp | some i => by simp
  right_inv i := by induction i using Fin.lastCases <;> simp

@[simp] theorem optionFinEquiv_none (n : ℕ) : optionFinEquiv n none = Fin.last n := by rfl
@[simp] theorem optionFinEquiv_some (n : ℕ) (i : Fin n) :
    optionFinEquiv n (some i) = i.castSucc := by rfl
@[simp] theorem optionFinEquiv_symm_last (n : ℕ) :
    (optionFinEquiv n).symm (Fin.last n) = none := by simp [optionFinEquiv]
@[simp] theorem optionFinEquiv_symm_castSucc (n : ℕ) (i : Fin n) :
    (optionFinEquiv n).symm i.castSucc = some i := by simp [optionFinEquiv]

/-- Attach a new vertex `Fin.last n` to `G : SimpleGraph (Fin n)` made adjacent precisely to the
vertices in `S : Finset (Fin n)`. -/
def attachFinCliqueGraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin (n + 1)) :=
  (SimpleGraph.attachCliqueGraph G (S : Set (Fin n))).comap (optionFinEquiv n).symm

/-- Definitional expansion of `attachFinCliqueGraph`. -/
theorem attachFinCliqueGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    attachFinCliqueGraph G S =
      (SimpleGraph.attachCliqueGraph G (S : Set (Fin n))).comap (optionFinEquiv n).symm := by rfl

@[simp, grind =]
theorem attachFinCliqueGraph_adj_castSucc_castSucc {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {i j : Fin n} :
    (attachFinCliqueGraph G S).Adj i.castSucc j.castSucc ↔ G.Adj i j := by
  rw [attachFinCliqueGraph_def, SimpleGraph.comap_adj, optionFinEquiv_symm_castSucc,
    optionFinEquiv_symm_castSucc, SimpleGraph.attachCliqueGraph_adj_some_some]

@[simp, grind =]
theorem attachFinCliqueGraph_adj_castSucc_last {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {i : Fin n} :
    (attachFinCliqueGraph G S).Adj i.castSucc (Fin.last n) ↔ i ∈ S := by
  rw [attachFinCliqueGraph_def, SimpleGraph.comap_adj, optionFinEquiv_symm_castSucc,
    optionFinEquiv_symm_last, SimpleGraph.attachCliqueGraph_adj_some_none, Finset.mem_coe]

@[simp, grind =]
theorem attachFinCliqueGraph_adj_last_castSucc {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {j : Fin n} :
    (attachFinCliqueGraph G S).Adj (Fin.last n) j.castSucc ↔ j ∈ S := by
  rw [attachFinCliqueGraph_def, SimpleGraph.comap_adj, optionFinEquiv_symm_last,
    optionFinEquiv_symm_castSucc, SimpleGraph.attachCliqueGraph_adj_none_some, Finset.mem_coe]

@[grind =]
theorem attachFinCliqueGraph_adj_last_last {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} :
    (attachFinCliqueGraph G S).Adj (Fin.last n) (Fin.last n) ↔ False := by
  simp [SimpleGraph.irrefl]

/-- Monotonicity of `attachFinCliqueGraph` in both the base graph and attachment finset. -/
theorem attachFinCliqueGraph_mono {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {S₁ S₂ : Finset (Fin n)} (hG : G₁ ≤ G₂) (hS : S₁ ⊆ S₂) :
    attachFinCliqueGraph G₁ S₁ ≤ attachFinCliqueGraph G₂ S₂ := by
  intro x y hadj
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · simp at hadj
  · exact attachFinCliqueGraph_adj_last_castSucc.mpr
      (hS (attachFinCliqueGraph_adj_last_castSucc.mp hadj))
  · exact attachFinCliqueGraph_adj_castSucc_last.mpr
      (hS (attachFinCliqueGraph_adj_castSucc_last.mp hadj))
  · exact attachFinCliqueGraph_adj_castSucc_castSucc.mpr
      (hG (attachFinCliqueGraph_adj_castSucc_castSucc.mp hadj))

@[simp]
theorem attachFinCliqueGraph_le_attachFinCliqueGraph_iff {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {S₁ S₂ : Finset (Fin n)} :
    attachFinCliqueGraph G₁ S₁ ≤ attachFinCliqueGraph G₂ S₂ ↔ G₁ ≤ G₂ ∧ S₁ ⊆ S₂ := by
  refine ⟨fun h ↦ ⟨fun u v huv ↦ ?_, fun u hu ↦ ?_⟩,
    fun ⟨hG, hS⟩ ↦ attachFinCliqueGraph_mono hG hS⟩
  · exact attachFinCliqueGraph_adj_castSucc_castSucc.mp
      (h (attachFinCliqueGraph_adj_castSucc_castSucc.mpr huv))
  · exact attachFinCliqueGraph_adj_castSucc_last.mp
      (h (attachFinCliqueGraph_adj_castSucc_last.mpr hu))

/-- Canonical graph isomorphism between `SimpleGraph.attachCliqueGraph G (S : Set (Fin n))` and
`attachFinCliqueGraph G S`. -/
def attachCliqueGraphIso {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph.attachCliqueGraph G (S : Set (Fin n)) ≃g attachFinCliqueGraph G S where
  toEquiv := optionFinEquiv n
  map_rel_iff' := by
    intro a b; rw [attachFinCliqueGraph_def, SimpleGraph.comap_adj,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] theorem attachCliqueGraphIso_apply {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (x : Option (Fin n)) :
    attachCliqueGraphIso G S x = optionFinEquiv n x := by rfl

@[simp] theorem attachCliqueGraphIso_symm_apply {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (y : Fin (n + 1)) :
    (attachCliqueGraphIso G S).symm y = (optionFinEquiv n).symm y := by rfl

/-- Attaching a new vertex to a `t`-clique of a `t`-tree yields a `t`-tree. -/
theorem isTTree_attachFinCliqueGraph {n t : ℕ} {H : SimpleGraph (Fin n)} {K : Finset (Fin n)}
    (hH : H.IsTTree t) (hK : H.IsNClique t K) :
    (attachFinCliqueGraph H K).IsTTree t :=
  (SimpleGraph.IsTTree.attach hH hK).comp_iso (attachCliqueGraphIso H K)

/-- `attachFinCliqueGraph B S` is `(ω + 1)`-clique-free if and only if `B` is
`(ω + 1)`-clique-free and `S` contains no `ω`-clique of `B`. -/
theorem attachFinCliqueGraph_cliqueFree_iff {n ω : ℕ} {B : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} :
    (attachFinCliqueGraph B S).CliqueFree (ω + 1) ↔
      B.CliqueFree (ω + 1) ∧ ∀ T : Finset (Fin n), T ⊆ S → ¬ B.IsNClique ω T := by
  classical
  refine ⟨fun hcf ↦ ⟨fun C hC ↦ ?_, fun T hTS hT ↦ ?_⟩, fun ⟨hB, hS⟩ C hC ↦ ?_⟩
  · refine hcf (C.map Fin.castSuccEmb) ⟨?_, by simp [hC.card_eq]⟩
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact attachFinCliqueGraph_adj_castSucc_castSucc.mpr
      (hC.isClique ha hb fun h ↦ hne (congrArg Fin.castSucc h))
  · have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
      exact fun x _ hx ↦ (Fin.castSucc_lt_last x).ne hx
    refine hcf (insert (Fin.last n) (T.map Fin.castSuccEmb)) ⟨?_, ?_⟩
    · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      refine ⟨?_, fun _ hx _ ↦ ?_⟩
      · rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact attachFinCliqueGraph_adj_castSucc_castSucc.mpr
          (hT.isClique ha hb fun h ↦ hne (congrArg Fin.castSucc h))
      · obtain ⟨x, hxT, rfl⟩ := by simpa using hx
        exact attachFinCliqueGraph_adj_last_castSucc.mpr (hTS hxT)
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hT.card_eq, add_comm]
  · by_cases hlast : Fin.last n ∈ C
    · let C' := C.erase (Fin.last n)
      let T : Finset (Fin n) := C'.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
      have hT_map : T.map Fin.castSuccEmb = C' := by
        ext x; simp only [Finset.mem_map, Fin.coe_castSuccEmb, Finset.mem_preimage, T]
        induction x using Fin.lastCases with
        | last => exact ⟨fun ⟨j, _, hj⟩ ↦ absurd hj (Fin.castSucc_lt_last j).ne,
            fun h ↦ absurd h (Finset.notMem_erase _ C)⟩
        | cast j => simp
      have hTS : T ⊆ S := fun j hj ↦ attachFinCliqueGraph_adj_castSucc_last.mp
        (hC.isClique (Finset.erase_subset _ _ (hT_map ▸ Finset.mem_map_of_mem _ hj))
          hlast (Fin.castSucc_lt_last j).ne)
      have hCcard : C.card = ω + 1 := hC.card_eq
      have hcard : T.card = ω := by
        have he := Finset.card_erase_of_mem hlast
        change C'.card = C.card - 1 at he; rw [← hT_map, Finset.card_map] at he; omega
      refine hS T hTS ⟨fun a ha b hb hne ↦ ?_, hcard⟩
      exact attachFinCliqueGraph_adj_castSucc_castSucc.mp (hC.isClique
        (Finset.erase_subset _ _ (hT_map ▸ Finset.mem_map_of_mem _ ha))
        (Finset.erase_subset _ _ (hT_map ▸ Finset.mem_map_of_mem _ hb))
        ((Fin.castSucc_injective n).ne hne))
    · let T : Finset (Fin n) := C.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
      have hT_map : T.map Fin.castSuccEmb = C := by
        ext x; simp only [Finset.mem_map, Fin.coe_castSuccEmb, Finset.mem_preimage, T]
        induction x using Fin.lastCases with
        | last => exact ⟨fun ⟨j, _, hj⟩ ↦ absurd hj (Fin.castSucc_lt_last j).ne,
            fun h ↦ (hlast h).elim⟩
        | cast j => simp
      have hcard : T.card = ω + 1 := by
        have hc := hC.card_eq; rw [← hT_map, Finset.card_map] at hc; exact hc
      exact hB T ⟨fun a ha b hb hne ↦ attachFinCliqueGraph_adj_castSucc_castSucc.mp (hC.isClique
        (hT_map ▸ Finset.mem_map_of_mem _ ha) (hT_map ▸ Finset.mem_map_of_mem _ hb)
        ((Fin.castSucc_injective n).ne hne)), hcard⟩

end AttachFin

/-! ### 2. Online Coloring Game -/

section OnlineGameDefs

/-- A valid game position at turn `i` with color set `C`: `H` is a `t`-tree on `Fin (t + i)`,
`B ≤ H` is the `(ω + 1)`-clique-free blue subgraph, and `φ` assigns measurable measure-`1`
subsets of `C` to all vertices, disjoint across blue edges. -/
def IsValidGamePosition (t ω i : ℕ) (C : Set ℝ) (H B : SimpleGraph (Fin (t + i)))
    (φ : Fin (t + i) → Set ℝ) : Prop :=
  H.IsTTree t ∧ B ≤ H ∧ B.CliqueFree (ω + 1) ∧
    (∀ u : Fin (t + i), MeasurableSet (φ u) ∧ volume (φ u) = 1 ∧ φ u ⊆ C) ∧
    ∀ ⦃u v : Fin (t + i)⦄, B.Adj u v → Disjoint (φ u) (φ v)

/-- Definitional expansion of `IsValidGamePosition`. -/
theorem isValidGamePosition_def (t ω i : ℕ) (C : Set ℝ) (H B : SimpleGraph (Fin (t + i)))
    (φ : Fin (t + i) → Set ℝ) :
    IsValidGamePosition t ω i C H B φ =
      (H.IsTTree t ∧ B ≤ H ∧ B.CliqueFree (ω + 1) ∧
        (∀ u : Fin (t + i), MeasurableSet (φ u) ∧ volume (φ u) = 1 ∧ φ u ⊆ C) ∧
        ∀ ⦃u v : Fin (t + i)⦄, B.Adj u v → Disjoint (φ u) (φ v)) := by rfl

theorem isValidGamePosition_iff (t ω i : ℕ) (C : Set ℝ) (H B : SimpleGraph (Fin (t + i)))
    (φ : Fin (t + i) → Set ℝ) :
    IsValidGamePosition t ω i C H B φ ↔
      H.IsTTree t ∧ B ≤ H ∧ B.CliqueFree (ω + 1) ∧
        (∀ u : Fin (t + i), MeasurableSet (φ u) ∧ volume (φ u) = 1 ∧ φ u ⊆ C) ∧
        ∀ ⦃u v : Fin (t + i)⦄, B.Adj u v → Disjoint (φ u) (φ v) := Iff.rfl

theorem IsValidGamePosition.isTTree {t ω i : ℕ} {C : Set ℝ} {H B : SimpleGraph (Fin (t + i))}
    {φ : Fin (t + i) → Set ℝ} (h : IsValidGamePosition t ω i C H B φ) : H.IsTTree t := h.1

theorem IsValidGamePosition.le {t ω i : ℕ} {C : Set ℝ} {H B : SimpleGraph (Fin (t + i))}
    {φ : Fin (t + i) → Set ℝ} (h : IsValidGamePosition t ω i C H B φ) : B ≤ H := h.2.1

theorem IsValidGamePosition.cliqueFree {t ω i : ℕ} {C : Set ℝ} {H B : SimpleGraph (Fin (t + i))}
    {φ : Fin (t + i) → Set ℝ} (h : IsValidGamePosition t ω i C H B φ) :
    B.CliqueFree (ω + 1) := h.2.2.1

theorem IsValidGamePosition.measurableSet {t ω i : ℕ} {C : Set ℝ}
    {H B : SimpleGraph (Fin (t + i))} {φ : Fin (t + i) → Set ℝ}
    (h : IsValidGamePosition t ω i C H B φ) (u : Fin (t + i)) :
    MeasurableSet (φ u) := (h.2.2.2.1 u).1

theorem IsValidGamePosition.volume_eq_one {t ω i : ℕ} {C : Set ℝ}
    {H B : SimpleGraph (Fin (t + i))} {φ : Fin (t + i) → Set ℝ}
    (h : IsValidGamePosition t ω i C H B φ) (u : Fin (t + i)) :
    volume (φ u) = 1 := (h.2.2.2.1 u).2.1

theorem IsValidGamePosition.subset {t ω i : ℕ} {C : Set ℝ} {H B : SimpleGraph (Fin (t + i))}
    {φ : Fin (t + i) → Set ℝ} (h : IsValidGamePosition t ω i C H B φ) (u : Fin (t + i)) :
    φ u ⊆ C := (h.2.2.2.1 u).2.2

theorem IsValidGamePosition.disjoint_of_adj {t ω i : ℕ} {C : Set ℝ}
    {H B : SimpleGraph (Fin (t + i))} {φ : Fin (t + i) → Set ℝ}
    (h : IsValidGamePosition t ω i C H B φ) {u v : Fin (t + i)} (hadj : B.Adj u v) :
    Disjoint (φ u) (φ v) := h.2.2.2.2 hadj

/-- A legal move by Bob chooses a `t`-clique `K` in `H` and a subset `S ⊆ K` of blue neighbors
such that attaching a new vertex adjacent in blue to `S` preserves `(ω + 1)`-clique-freeness. -/
def IsLegalBobMove {n : ℕ} (t ω : ℕ) (H B : SimpleGraph (Fin n))
    (K S : Finset (Fin n)) : Prop :=
  H.IsNClique t K ∧ S ⊆ K ∧ (attachFinCliqueGraph B S).CliqueFree (ω + 1)

/-- Definitional expansion of `IsLegalBobMove`. -/
theorem isLegalBobMove_def {n : ℕ} (t ω : ℕ) (H B : SimpleGraph (Fin n))
    (K S : Finset (Fin n)) :
    IsLegalBobMove t ω H B K S =
      (H.IsNClique t K ∧ S ⊆ K ∧ (attachFinCliqueGraph B S).CliqueFree (ω + 1)) := by rfl

theorem isLegalBobMove_iff {n : ℕ} (t ω : ℕ) (H B : SimpleGraph (Fin n))
    (K S : Finset (Fin n)) :
    IsLegalBobMove t ω H B K S ↔
      H.IsNClique t K ∧ S ⊆ K ∧ (attachFinCliqueGraph B S).CliqueFree (ω + 1) := Iff.rfl

theorem IsLegalBobMove.isNClique {n t ω : ℕ} {H B : SimpleGraph (Fin n)} {K S : Finset (Fin n)}
    (h : IsLegalBobMove t ω H B K S) : H.IsNClique t K := h.1

theorem IsLegalBobMove.subset {n t ω : ℕ} {H B : SimpleGraph (Fin n)} {K S : Finset (Fin n)}
    (h : IsLegalBobMove t ω H B K S) : S ⊆ K := h.2.1

theorem IsLegalBobMove.cliqueFree {n t ω : ℕ} {H B : SimpleGraph (Fin n)} {K S : Finset (Fin n)}
    (h : IsLegalBobMove t ω H B K S) : (attachFinCliqueGraph B S).CliqueFree (ω + 1) := h.2.2

/-- A legal response by Alice assigns a measurable set `A ⊆ C` of measure `1` disjoint from `φ u`
for every blue neighbor `u ∈ S`. -/
def IsLegalAliceResponse {n : ℕ} (C : Set ℝ) (φ : Fin n → Set ℝ)
    (S : Finset (Fin n)) (A : Set ℝ) : Prop :=
  MeasurableSet A ∧ volume A = 1 ∧ A ⊆ C ∧ ∀ u ∈ S, Disjoint A (φ u)

/-- Definitional expansion of `IsLegalAliceResponse`. -/
theorem isLegalAliceResponse_def {n : ℕ} (C : Set ℝ) (φ : Fin n → Set ℝ)
    (S : Finset (Fin n)) (A : Set ℝ) :
    IsLegalAliceResponse C φ S A =
      (MeasurableSet A ∧ volume A = 1 ∧ A ⊆ C ∧ ∀ u ∈ S, Disjoint A (φ u)) := by rfl

theorem isLegalAliceResponse_iff {n : ℕ} (C : Set ℝ) (φ : Fin n → Set ℝ)
    (S : Finset (Fin n)) (A : Set ℝ) :
    IsLegalAliceResponse C φ S A ↔
      MeasurableSet A ∧ volume A = 1 ∧ A ⊆ C ∧ ∀ u ∈ S, Disjoint A (φ u) := Iff.rfl

theorem IsLegalAliceResponse.measurableSet {n : ℕ} {C : Set ℝ} {φ : Fin n → Set ℝ}
    {S : Finset (Fin n)} {A : Set ℝ} (h : IsLegalAliceResponse C φ S A) : MeasurableSet A := h.1

theorem IsLegalAliceResponse.volume_eq_one {n : ℕ} {C : Set ℝ} {φ : Fin n → Set ℝ}
    {S : Finset (Fin n)} {A : Set ℝ} (h : IsLegalAliceResponse C φ S A) : volume A = 1 := h.2.1

theorem IsLegalAliceResponse.subset {n : ℕ} {C : Set ℝ} {φ : Fin n → Set ℝ}
    {S : Finset (Fin n)} {A : Set ℝ} (h : IsLegalAliceResponse C φ S A) : A ⊆ C := h.2.2.1

theorem IsLegalAliceResponse.disjoint_of_mem {n : ℕ} {C : Set ℝ} {φ : Fin n → Set ℝ}
    {S : Finset (Fin n)} {A : Set ℝ} (h : IsLegalAliceResponse C φ S A) {u : Fin n} (hu : u ∈ S) :
    Disjoint A (φ u) := h.2.2.2 u hu

/-- Stepping through a legal Bob move and a legal Alice response advances a valid game position from
turn `i` to turn `i + 1`. -/
theorem isValidGamePosition_attachFinCliqueGraph {t ω i : ℕ} {C : Set ℝ}
    {H B : SimpleGraph (Fin (t + i))} {φ : Fin (t + i) → Set ℝ}
    {K S : Finset (Fin (t + i))} {A : Set ℝ}
    (hpos : IsValidGamePosition t ω i C H B φ) (hbob : IsLegalBobMove t ω H B K S)
    (halice : IsLegalAliceResponse C φ S A) :
    IsValidGamePosition t ω (i + 1) C (attachFinCliqueGraph H K) (attachFinCliqueGraph B S)
      (Fin.snoc φ A) := by
  refine ⟨isTTree_attachFinCliqueGraph hpos.isTTree hbob.1,
    attachFinCliqueGraph_mono hpos.le hbob.2.1, hbob.2.2, fun u ↦ ?_, fun u v hadj ↦ ?_⟩
  · induction u using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using ⟨halice.1, halice.2.1, halice.2.2.1⟩
    | cast j => simpa [Fin.snoc_castSucc] using
        ⟨hpos.measurableSet j, hpos.volume_eq_one j, hpos.subset j⟩
  · induction u using Fin.lastCases <;> induction v using Fin.lastCases
    · simp at hadj
    · rename_i v
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using
        halice.2.2.2 v (attachFinCliqueGraph_adj_last_castSucc.mp hadj)
    · rename_i u
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using
        (halice.2.2.2 u (attachFinCliqueGraph_adj_castSucc_last.mp hadj)).symm
    · rename_i u v
      simpa [Fin.snoc_castSucc] using
        hpos.disjoint_of_adj (attachFinCliqueGraph_adj_castSucc_castSucc.mp hadj)

/-- Alice has a winning strategy for `rem` remaining turns starting from game position `(H, B, φ)`
at turn `i` using color set `C`. -/
def AliceWinsFrom (t ω : ℕ) (C : Set ℝ) (i : ℕ) :
    ℕ → SimpleGraph (Fin (t + i)) → SimpleGraph (Fin (t + i)) →
      (Fin (t + i) → Set ℝ) → Prop
  | 0, _, _, _ => True
  | rem + 1, H, B, φ =>
    ∀ K S : Finset (Fin (t + i)), IsLegalBobMove t ω H B K S →
      ∃ A : Set ℝ, IsLegalAliceResponse C φ S A ∧
        AliceWinsFrom t ω C (i + 1) rem (attachFinCliqueGraph H K)
          (attachFinCliqueGraph B S) (Fin.snoc φ A)

@[simp] theorem aliceWinsFrom_zero_iff (t ω : ℕ) (C : Set ℝ) (i : ℕ)
    (H B : SimpleGraph (Fin (t + i))) (φ : Fin (t + i) → Set ℝ) :
    AliceWinsFrom t ω C i 0 H B φ ↔ True := Iff.rfl

theorem aliceWinsFrom_succ_iff (t ω : ℕ) (C : Set ℝ) (i rem : ℕ)
    (H B : SimpleGraph (Fin (t + i))) (φ : Fin (t + i) → Set ℝ) :
    AliceWinsFrom t ω C i (rem + 1) H B φ ↔
      ∀ K S : Finset (Fin (t + i)), IsLegalBobMove t ω H B K S →
        ∃ A : Set ℝ, IsLegalAliceResponse C φ S A ∧
          AliceWinsFrom t ω C (i + 1) rem (attachFinCliqueGraph H K)
            (attachFinCliqueGraph B S) (Fin.snoc φ A) := Iff.rfl

/-- Alice has a winning strategy for the `N`-turn online coloring game for `K_{ω+1}`-free partial
`t`-trees using color set `C`. -/
def AliceHasWinningStrategy (t ω N : ℕ) (C : Set ℝ) : Prop :=
  ∃ φ₀ : Fin t → Set ℝ,
    IsValidGamePosition t ω 0 C (⊤ : SimpleGraph (Fin t)) (⊥ : SimpleGraph (Fin t)) φ₀ ∧
      AliceWinsFrom t ω C 0 N (⊤ : SimpleGraph (Fin t)) (⊥ : SimpleGraph (Fin t)) φ₀

theorem aliceHasWinningStrategy_iff (t ω N : ℕ) (C : Set ℝ) :
    AliceHasWinningStrategy t ω N C ↔
      ∃ φ₀ : Fin t → Set ℝ,
        IsValidGamePosition t ω 0 C (⊤ : SimpleGraph (Fin t)) (⊥ : SimpleGraph (Fin t)) φ₀ ∧
          AliceWinsFrom t ω C 0 N (⊤ : SimpleGraph (Fin t)) (⊥ : SimpleGraph (Fin t)) φ₀ :=
  Iff.rfl

/-- Antitonicity of `AliceWinsFrom` in the number of remaining turns. -/
theorem AliceWinsFrom.mono_turn {t ω : ℕ} {C : Set ℝ} {i rem₁ rem₂ : ℕ}
    {H B : SimpleGraph (Fin (t + i))} {φ : Fin (t + i) → Set ℝ}
    (h : AliceWinsFrom t ω C i rem₂ H B φ) (hle : rem₁ ≤ rem₂) :
    AliceWinsFrom t ω C i rem₁ H B φ := by
  induction rem₁ generalizing i rem₂ H B φ with
  | zero => simp
  | succ rem₁ ih =>
    obtain ⟨rem₂', rfl⟩ : ∃ rem₂', rem₂ = rem₂' + 1 := ⟨rem₂ - 1, by omega⟩
    rw [aliceWinsFrom_succ_iff] at h ⊢
    intro K S hbob
    obtain ⟨A, halice, hnext⟩ := h K S hbob
    exact ⟨A, halice, ih hnext (by omega)⟩

/-- Monotonicity of `AliceWinsFrom` in the color set `C`. -/
theorem AliceWinsFrom.mono_colorSet {t ω : ℕ} {C₁ C₂ : Set ℝ} {i rem : ℕ}
    {H B : SimpleGraph (Fin (t + i))} {φ : Fin (t + i) → Set ℝ}
    (h : AliceWinsFrom t ω C₁ i rem H B φ) (hC : C₁ ⊆ C₂) :
    AliceWinsFrom t ω C₂ i rem H B φ := by
  induction rem generalizing i H B φ with
  | zero => simp
  | succ rem ih =>
    rw [aliceWinsFrom_succ_iff] at h ⊢
    intro K S hbob
    obtain ⟨A, halice, hnext⟩ := h K S hbob
    exact ⟨A, ⟨halice.1, halice.2.1, halice.2.2.1.trans hC, halice.2.2.2⟩, ih hnext⟩

/-- Antitonicity of `AliceHasWinningStrategy` in the turn count `N`. -/
theorem AliceHasWinningStrategy.mono_turn {t ω N₁ N₂ : ℕ} {C : Set ℝ}
    (h : AliceHasWinningStrategy t ω N₂ C) (hle : N₁ ≤ N₂) :
    AliceHasWinningStrategy t ω N₁ C :=
  let ⟨φ₀, hpos, hwin⟩ := h; ⟨φ₀, hpos, hwin.mono_turn hle⟩

/-- Monotonicity of `AliceHasWinningStrategy` in the color set `C`. -/
theorem AliceHasWinningStrategy.mono_colorSet {t ω N : ℕ} {C₁ C₂ : Set ℝ}
    (h : AliceHasWinningStrategy t ω N C₁) (hC : C₁ ⊆ C₂) :
    AliceHasWinningStrategy t ω N C₂ := by
  obtain ⟨φ₀, hpos, hwin⟩ := h
  refine ⟨φ₀, ⟨hpos.isTTree, hpos.le, hpos.cliqueFree, fun u ↦ ⟨hpos.measurableSet u,
    hpos.volume_eq_one u, (hpos.subset u).trans hC⟩, fun _ _ hadj ↦ hpos.disjoint_of_adj hadj⟩,
    hwin.mono_colorSet hC⟩

/-- If `1 ≤ t` and Alice has a winning strategy using a finite-measure color set `C`, then
`1 ≤ (volume C).toReal`. -/
theorem AliceHasWinningStrategy.one_le_toReal_volume {t ω N : ℕ} {C : Set ℝ}
    (h : AliceHasWinningStrategy t ω N C) (ht : 1 ≤ t) (hfin : volume C ≠ ⊤) :
    1 ≤ (volume C).toReal := by
  obtain ⟨φ₀, hpos, _⟩ := h
  let u₀ : Fin (t + 0) := ⟨0, by omega⟩
  have hle : (1 : ENNReal) ≤ volume C :=
    (hpos.volume_eq_one u₀).symm.trans_le (measure_mono (hpos.subset u₀))
  simpa using ENNReal.toReal_mono hfin hle

/-- Unconditional non-vacuity and non-triviality witness for a concrete `t = 2`, `ω = 2` online
game step: `(⊤, ⊥)` with constant `(0, 1)` coloring is valid, Bob's move `(Finset.univ, {0})` and
Alice's response `(1, 2)` are legal and advance to a valid turn-`1` position, while
`(Finset.univ, Finset.univ)` is illegal when `B = ⊤` because attaching a new vertex adjacent in
blue to both vertices creates a `K_3`. -/
theorem exists_nontrivial_onlineGame_step :
    let φ₀ : Fin 2 → Set ℝ := fun _ ↦ Set.Ioo (0 : ℝ) 1
    IsValidGamePosition 2 2 0 (Set.Ioo 0 3) ⊤ ⊥ φ₀ ∧
      IsLegalBobMove 2 2 (⊤ : SimpleGraph (Fin 2)) ⊥ Finset.univ {0} ∧
      IsLegalAliceResponse (Set.Ioo 0 3) φ₀ {0} (Set.Ioo 1 2) ∧
      IsValidGamePosition 2 2 1 (Set.Ioo 0 3)
        (attachFinCliqueGraph ⊤ Finset.univ) (attachFinCliqueGraph ⊥ {0})
        (Fin.snoc φ₀ (Set.Ioo 1 2)) ∧
      ¬ IsLegalBobMove 2 2 (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
        Finset.univ Finset.univ := by
  intro φ₀
  have hpos₀ : IsValidGamePosition 2 2 0 (Set.Ioo 0 3) ⊤ ⊥ φ₀ := by
    refine (isValidGamePosition_iff _ _ _ _ _ _ _).mpr
      ⟨SimpleGraph.isTTree_top_fin 2, bot_le, SimpleGraph.cliqueFree_bot (by omega),
        fun _ ↦ ⟨measurableSet_Ioo, by rw [Real.volume_Ioo]; norm_num,
          Set.Ioo_subset_Ioo (by norm_num) (by norm_num)⟩,
        fun _ _ hadj ↦ by simp at hadj⟩
  have hbob : IsLegalBobMove 2 2 (⊤ : SimpleGraph (Fin 2)) ⊥ Finset.univ {0} := by
    refine (isLegalBobMove_iff _ _ _ _ _ _).mpr
      ⟨⟨fun _ _ _ _ hne ↦ hne, Fintype.card_fin 2⟩, Finset.subset_univ _,
        attachFinCliqueGraph_cliqueFree_iff.mpr
          ⟨SimpleGraph.cliqueFree_bot (by omega), fun T hTsub hTcl ↦ ?_⟩⟩
    have hcard := Finset.card_le_card hTsub
    rw [hTcl.card_eq, Finset.card_singleton] at hcard
    omega
  have halice : IsLegalAliceResponse (Set.Ioo 0 3) φ₀ {0} (Set.Ioo 1 2) := by
    refine (isLegalAliceResponse_iff _ _ _ _).mpr
      ⟨measurableSet_Ioo, by rw [Real.volume_Ioo]; norm_num,
        Set.Ioo_subset_Ioo (by norm_num) (by norm_num), fun u _ ↦ ?_⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    linarith [hx₁.1, hx₂.2]
  refine ⟨hpos₀, hbob, halice, isValidGamePosition_attachFinCliqueGraph hpos₀ hbob halice,
    fun h ↦ (attachFinCliqueGraph_cliqueFree_iff.mp h.cliqueFree).2 Finset.univ Finset.Subset.rfl
      ⟨fun _ _ _ _ hne ↦ hne, Fintype.card_fin 2⟩⟩

end OnlineGameDefs

/-! ### 3. Small-Clique Padding -/

section SmallCliquePadding

/-- Every clique of size at most `t` in a `t`-tree `H` is contained in a `t`-clique of `H`
(generalizing the `t ≥ 1` hypothesis in the source paper to all `t : ℕ`). -/
theorem tTree_clique_subset_nClique {t : ℕ} {V : Type*} {H : SimpleGraph V} (hH : H.IsTTree t)
    {K : Finset V} (hK : H.IsClique (K : Set V)) (hKcard : K.card ≤ t) :
    ∃ K' : Finset V, K ⊆ K' ∧ H.IsNClique t K' :=
  hH.exists_isNClique_subset hK hKcard

/-- If Bob wishes to attach a vertex to a small clique `K` (`K.card ≤ t`) with blue subset
`S ⊆ K`, we may extend `K` to a `t`-clique `K'` of `H` and obtain Alice's winning response. -/
theorem aliceWinsFrom_of_smallClique {t ω : ℕ} {C : Set ℝ} {i rem : ℕ}
    {H B : SimpleGraph (Fin (t + i))} {φ : Fin (t + i) → Set ℝ}
    {K S : Finset (Fin (t + i))}
    (hwin : AliceWinsFrom t ω C i (rem + 1) H B φ) (hH : H.IsTTree t)
    (hK : H.IsClique (K : Set (Fin (t + i)))) (hKcard : K.card ≤ t) (hSK : S ⊆ K)
    (hcf : (attachFinCliqueGraph B S).CliqueFree (ω + 1)) :
    ∃ K' : Finset (Fin (t + i)), K ⊆ K' ∧ H.IsNClique t K' ∧
      ∃ A : Set ℝ, IsLegalAliceResponse C φ S A ∧
        AliceWinsFrom t ω C (i + 1) rem (attachFinCliqueGraph H K')
          (attachFinCliqueGraph B S) (Fin.snoc φ A) := by
  obtain ⟨K', hKK', hK'⟩ := tTree_clique_subset_nClique hH hK hKcard
  obtain ⟨A, hA, hnext⟩ := (aliceWinsFrom_succ_iff t ω C i rem H B φ).mp hwin K' S
    ⟨hK', hSK.trans hKK', hcf⟩
  exact ⟨K', hKK', hK', A, hA, hnext⟩

/-- Any `(ω + 1)`-clique-free simple graph has clique number at most `ω`. -/
theorem cliqueNum_le_of_cliqueFree_succ {V : Type*} {G : SimpleGraph V} {ω : ℕ}
    (h : G.CliqueFree (ω + 1)) : G.cliqueNum ≤ ω := by
  by_contra! hlt
  have hne : {n : ℕ | ∃ s : Finset V, G.IsNClique n s}.Nonempty :=
    ⟨0, ∅, by simp⟩
  have hmem : ∀ n ∈ {n : ℕ | ∃ s : Finset V, G.IsNClique n s}, n ≤ ω := by
    rintro n ⟨s, hs⟩
    by_contra! hgt
    obtain ⟨t, hts, ht⟩ :=
      Finset.exists_subset_card_eq (by have := hs.card_eq; omega : ω + 1 ≤ s.card)
    exact h t ⟨hs.isClique.subset hts, ht⟩
  exact not_le_of_gt hlt (csSup_le hne hmem)

end SmallCliquePadding

end Papers.arxiv_2302_09028
