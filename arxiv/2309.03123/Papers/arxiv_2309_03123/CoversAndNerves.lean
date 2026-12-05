module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliy Baryshnikov, Joseph Root, "A
   Topological Proof of The Gibbard-Satterthwaite Theorem", arXiv:2309.03123 (v1),
   https://arxiv.org/abs/2309.03123v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.OpenNerveHomotopy.General
public import Papers.arxiv_2309_03123.SocialChoiceBasic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere

import TauCeti.AlgebraicTopology.Sphere.Contractible

/-!
# Covers, Nerves, and the Social Choice Simplicial Map

This module formalizes Section 3 (*Topological Background*) and Section 4.1 (*The setup*, plus the
first lemma of Section 4.2) of Yuliy Baryshnikov and Joseph Root, *A Topological Proof of the
Gibbard-Satterthwaite Theorem* (`arXiv:2309.03123v1`), under standard Lean axioms:

1. **Nerve Lemma** (`main.tex:129-131`): for a paracompact Hausdorff
   topological space `X` and a good open covering `U` of `X` whose nonempty finite intersections
   are contractible, the geometric realization of its vertex nerve `coveringNerve U` (and of
   `AbstractSimplicialComplex.nerve U hU` when all `U i` are nonempty) is homotopy equivalent to
   `X` (`nerve_lemma`, `nerve_lemma_of_nonempty`). We also construct the 6-point non-Hausdorff
   pseudocircle (`FinitePseudocircle`, `isEmpty_homotopyEquiv_finitePseudocircle`) witnessing that
   paracompactness/separation cannot be dropped from `nerve_lemma`.
2. **Covers and nerves of preferences, profiles, and outcomes** (`main.tex:146-153`):
   - `OrderedPair n`: ordered pairs `(i, j)` of alternatives in `Fin n` with `i < j`.
   - `PrefVertex n = OrderedPair n × Bool`: index set `I_P` of single-voter comparison sets
     `U_{ij}^+ = {≻ ∈ P : i ≻ j}` (`true`) and `U_{ij}^- = {≻ ∈ P : j ≻ i}` (`false`), and its
     nerve `prefNerve n` (`N_P`).
   - `ProfileVertex n N = OrderedPair n × (Fin N → Bool)`: index set `I_𝒫` of profile comparison
     sets `U_{ij}^σ = {P ∈ 𝒫 : ∀ l, P_l ∈ U_{ij}^{σ_l}}`, and its nerve `profileNerve n N` (`N_𝒫`).
   - `outcomeCoverSet i = {a : Fin n | a ≠ i}` (`U_i = A \ {a_i}`) and its nerve `outcomeNerve n`
     (`N_A`) when `2 ≤ n`, together with maximal facets `outcomeFacet x` (`F_x`, `main.tex:175`).
3. **Induced simplicial map of a monotonic unanimous social choice function**
   (`main.tex:155-160`): for `2 ≤ n`, if
   `f : Profile (Fin n) N → Fin n` is Maskin monotonic and unanimous, then for each
   `(p, σ) : ProfileVertex n N` either `f '' U_{ij}^σ ⊆ U_i` (so `f^s(p, σ) = i`) or
   `f '' U_{ij}^σ ⊆ U_j` (so `f^s(p, σ) = j`), yielding a well-defined simplicial map
   `inducedSimplicialMap : N_𝒫 → N_A` and continuous realization map `inducedRealizationMap`.
4. **Topology of `N_A`** (`main.tex:167-173`): for `n ≥ 2` (in particular `n ≥ 3`),
   `outcomeNerve (d + 2)` equals `standardSuccSimplexBoundary d`, so its geometric realization is
   homeomorphic and homotopy equivalent to the `(n - 2)`-sphere
   (`outcomeNerveHomotopyEquivSphere`).

## Main declarations

- `Papers.arxiv_2309_03123.coveringNerve`, `Papers.arxiv_2309_03123.nerve_lemma`,
  `Papers.arxiv_2309_03123.nerve_lemma_of_nonempty`,
  `Papers.arxiv_2309_03123.FinitePseudocircle`,
  `Papers.arxiv_2309_03123.isEmpty_homotopyEquiv_finitePseudocircle`
- `Papers.arxiv_2309_03123.OrderedPair`, `Papers.arxiv_2309_03123.PrefVertex`,
  `Papers.arxiv_2309_03123.ProfileVertex`, `Papers.arxiv_2309_03123.prefNerve`,
  `Papers.arxiv_2309_03123.profileNerve`, `Papers.arxiv_2309_03123.outcomeNerve`
- `Papers.arxiv_2309_03123.inducedVertexMap`, `Papers.arxiv_2309_03123.inducedSimplicialMap`,
  `Papers.arxiv_2309_03123.inducedRealizationMap`
- `Papers.arxiv_2309_03123.outcomeNerve_eq_standardSuccSimplexBoundary`,
  `Papers.arxiv_2309_03123.outcomeNerveHomeomorphSphere`,
  `Papers.arxiv_2309_03123.outcomeNerveHomotopyEquivSphere`

## Source correspondence

- `main.tex:125-131`: `coveringNerve`, `nerve_lemma`,
  `nerve_lemma_of_nonempty`.
- `main.tex:146-153, 175`: `prefCoverSet`, `prefNerve`, `profileCoverSet`, `profileNerve`,
  `outcomeCoverSet`, `outcomeNerve`, `outcomeFacet`.
- `main.tex:155-160`: `inducedVertexMap`,
  `inducedVertexMap_eq_fst_of_subset`, `inducedVertexMap_eq_snd_of_subset`,
  `inducedSimplicialMap`, `inducedRealizationMap`.
- `main.tex:167-173`: `outcomeNerve_eq_standardSuccSimplexBoundary`,
  `outcomeNerveHomeomorphSphere`, `outcomeNerveHomotopyEquivSphere`.

## Formalization Notes

- At `main.tex:129-131`, the Nerve Lemma is stated for an arbitrary
  topological space `X` without paracompactness/separation hypotheses (citing Hatcher's *Algebraic
  Topology*, where Corollary 4G.3 assumes paracompactness). On the 6-point finite topological space
  `FinitePseudocircle`, `finitePseudocircleCover` is a good open cover whose nerve is `∂Δ² ≃ S¹`,
  yet `isEmpty_homotopyEquiv_finitePseudocircle` shows `|N_U|` and `X` are not homotopy equivalent.
  `nerve_lemma` includes `[T2Space X] [ParacompactSpace X]`, which holds for every metric space and
  in particular for the arrangement manifold `M` in Section 4.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_03123

open AbstractSimplicialComplex PreAbstractSimplicialComplex SocialChoice

universe u

/-! ### 1. The Nerve Lemma (`main.tex:129-131`) -/

/-- Vertex nerve `N_U` of an indexed family `U : ι → Set X`, indexed by its active vertices
`V(N_U) = {i : ι // (U i).Nonempty}` (`main.tex:115, 119, 125`). -/
def coveringNerve {X : Type u} {ι : Type u} (U : ι → Set X) :
    AbstractSimplicialComplex { i : ι // (U i).Nonempty } :=
  AbstractSimplicialComplex.nerve (fun i : { i : ι // (U i).Nonempty } ↦ U i.1) (fun i ↦ i.2)

theorem coveringNerve_def {X : Type u} {ι : Type u} (U : ι → Set X) :
    coveringNerve U =
      AbstractSimplicialComplex.nerve (fun i : { i : ι // (U i).Nonempty } ↦ U i.1)
        (fun i ↦ i.2) := by
  rfl

@[simp]
theorem mem_coveringNerve_iff {X : Type u} {ι : Type u} {U : ι → Set X}
    {σ : Finset { i : ι // (U i).Nonempty }} :
    σ ∈ coveringNerve U ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i.1).Nonempty := by
  rw [coveringNerve_def, AbstractSimplicialComplex.mem_nerve_iff]

/-- **Lemma (Nerve lemma)** (`main.tex:129-131`): Given a paracompact
Hausdorff topological space `X` and a good open covering `U : ι → Set X` (open sets whose union is
`Set.univ` and whose nonempty finite intersections are contractible), the geometric realization of
the nerve `coveringNerve U` is homotopy equivalent to `X`. -/
def nerve_lemma {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {ι : Type u} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    ContinuousMap.HomotopyEquiv (Realization (coveringNerve U)) X := by
  classical
  refine nerveHomotopyEquivOfIUnionEqUniv
    (fun i : { i : ι // (U i).Nonempty } ↦ U i.1)
    (fun i ↦ hopen i.1) (fun i ↦ i.2) ?_ ?_
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ i, U i := hcover ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i, ⟨x, hxi⟩⟩, hxi⟩
  · intro s hs hne
    have hEq : (⋂ i ∈ s, U i.1) = ⋂ j ∈ s.image Subtype.val, U j := by
      ext x
      simp
    rw [hEq]
    exact hgood (s.image Subtype.val) (hs.image _) (hEq ▸ hne)

@[simp]
theorem nerve_lemma_symm_symm {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {ι : Type u} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    (nerve_lemma U hopen hcover hgood).symm.symm =
      nerve_lemma U hopen hcover hgood := by
  rfl

/-- Specialization of `nerve_lemma` when every open set `U i` in the covering is nonempty, directly
on `AbstractSimplicialComplex.nerve U hU`. -/
def nerve_lemma_of_nonempty {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {ι : Type u} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hcover : ⋃ i, U i = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i)) :
    ContinuousMap.HomotopyEquiv (Realization (AbstractSimplicialComplex.nerve U hU)) X :=
  nerveHomotopyEquivOfIUnionEqUniv U hopen hU hcover hgood

/-- Six-point non-Hausdorff finite topological space providing a counterexample to the Nerve Lemma
when paracompactness/separation is omitted (`main.tex:129-131`). -/
inductive FinitePseudocircle : Type
  /-- Open-singleton point `a_j` belonging to `U_i` for `i ≠ j`. -/
  | openPt (j : Fin 3)
  /-- Closed point `b_i` belonging solely to `U_i`. -/
  | closedPt (i : Fin 3)
  deriving DecidableEq, Fintype

/-- The three basic open sets `U_i = {closedPt i} ∪ {openPt j | j ≠ i}` on `FinitePseudocircle`. -/
def finitePseudocircleCover (i : Fin 3) : Set FinitePseudocircle :=
  { x | x = .closedPt i ∨ ∃ j : Fin 3, j ≠ i ∧ x = .openPt j }

/-- Topology on `FinitePseudocircle` where `s` is open iff whenever `closedPt i ∈ s`, `U_i ⊆ s`. -/
instance instTopologicalSpaceFinitePseudocircle : TopologicalSpace FinitePseudocircle where
  IsOpen s := ∀ i : Fin 3, .closedPt i ∈ s → finitePseudocircleCover i ⊆ s
  isOpen_univ _ _ := Set.subset_univ _
  isOpen_inter _ _ hs ht i hi := Set.subset_inter (hs i hi.1) (ht i hi.2)
  isOpen_sUnion _ hS i hi := by
    obtain ⟨t, htS, hit⟩ := Set.mem_sUnion.mp hi
    exact (hS t htS i hit).trans (Set.subset_sUnion_of_mem htS)

private lemma isOpen_finitePseudocircle_iff {s : Set FinitePseudocircle} :
    IsOpen s ↔ ∀ i : Fin 3, .closedPt i ∈ s → finitePseudocircleCover i ⊆ s :=
  Iff.rfl

/-- Every set in `finitePseudocircleCover` is open in `FinitePseudocircle`. -/
theorem isOpen_finitePseudocircleCover (i : Fin 3) : IsOpen (finitePseudocircleCover i) := by
  rw [isOpen_finitePseudocircle_iff]
  intro j hj
  rcases hj with hEq | ⟨_, _, hEq⟩
  · cases FinitePseudocircle.closedPt.inj hEq
    exact Set.Subset.rfl
  · cases hEq

/-- Every set in `finitePseudocircleCover` is nonempty. -/
theorem finitePseudocircleCover_nonempty (i : Fin 3) : (finitePseudocircleCover i).Nonempty :=
  ⟨.closedPt i, Or.inl rfl⟩

/-- `finitePseudocircleCover` covers `FinitePseudocircle`. -/
theorem iUnion_finitePseudocircleCover_eq_univ :
    (⋃ i : Fin 3, finitePseudocircleCover i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  cases x with
  | openPt j =>
    refine ⟨j + 1, Or.inr ⟨j, ?_, rfl⟩⟩
    fin_cases j <;> decide
  | closedPt i =>
    exact ⟨i, Or.inl rfl⟩

private lemma contractibleSpace_finitePseudocircleCover_single (i : Fin 3) :
    ContractibleSpace ↥(finitePseudocircleCover i) := by
  let p₀ : ↥(finitePseudocircleCover i) := ⟨.closedPt i, Or.inl rfl⟩
  have hopen_univ : ∀ v : Set ↥(finitePseudocircleCover i), IsOpen v → p₀ ∈ v → v = Set.univ := by
    intro v hv hp₀
    rw [isOpen_induced_iff] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact (isOpen_finitePseudocircle_iff.mp hs) i hp₀ hx
  let H : C(unitInterval × ↥(finitePseudocircleCover i), ↥(finitePseudocircleCover i)) :=
    { toFun := fun q ↦ if (q.1 : ℝ) < 1 then q.2 else p₀
      continuous_toFun := by
        rw [continuous_def]
        intro v hv
        by_cases hp : p₀ ∈ v
        · rw [hopen_univ v hv hp]
          exact isOpen_univ
        · have hpre : (fun q : unitInterval × ↥(finitePseudocircleCover i) ↦
              if (q.1 : ℝ) < 1 then q.2 else p₀) ⁻¹' v =
              { t : unitInterval | (t : ℝ) < 1 } ×ˢ v := by
            ext ⟨t, x⟩
            simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
            split_ifs with ht
            · exact ⟨fun hx ↦ ⟨ht, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
            · exact ⟨fun h ↦ absurd h hp, fun ⟨hlt, _⟩ ↦ absurd hlt ht⟩
          rw [hpre]
          exact (isOpen_lt continuous_subtype_val continuous_const).prod hv }
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨p₀, ⟨{
    toContinuousMap := H
    map_zero_left := fun x ↦ by simp [H]
    map_one_left := fun x ↦ by simp [H] }⟩⟩

/-- Every nonempty intersection of sets in `finitePseudocircleCover` is contractible, so
`finitePseudocircleCover` is a good open covering of `FinitePseudocircle` (`main.tex:127`). -/
theorem contractibleSpace_iInter_finitePseudocircleCover (s : Finset (Fin 3)) (hs : s.Nonempty)
    (hne : (⋂ i ∈ s, finitePseudocircleCover i).Nonempty) :
    ContractibleSpace ↥(⋂ i ∈ s, finitePseudocircleCover i) := by
  have hnot_univ : s ≠ Finset.univ := by
    intro hEq
    subst hEq
    obtain ⟨x, hx⟩ := hne
    cases x with
    | openPt j =>
      rcases Set.mem_iInter₂.mp hx j (Finset.mem_univ j) with h | ⟨k, hkj, hk⟩
      · cases h
      · exact hkj (FinitePseudocircle.openPt.inj hk).symm
    | closedPt i =>
      rcases Set.mem_iInter₂.mp hx (i + 1) (Finset.mem_univ _) with h | ⟨_, _, h⟩
      · have hi : i = i + 1 := FinitePseudocircle.closedPt.inj h
        fin_cases i <;> simp at hi
      · cases h
  have hcard : s.card = 1 ∨ s.card = 2 := by
    have hpos : 0 < s.card := Finset.card_pos.mpr hs
    have hlt : s.card < 3 := by
      have hle : s.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ s
      have hne3 : s.card ≠ Fintype.card (Fin 3) := fun hc ↦
        hnot_univ (Finset.eq_univ_of_card s hc)
      change s.card < 3
      simp only [Fintype.card_fin] at hle hne3
      omega
    omega
  rcases hcard with hc1 | hc2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
    have hEq : (⋂ j ∈ ({i} : Finset (Fin 3)), finitePseudocircleCover j) =
        finitePseudocircleCover i := by
      simp
    rw [hEq]
    exact contractibleSpace_finitePseudocircleCover_single i
  · have hsub : Subsingleton ↥(⋂ j ∈ s, finitePseudocircleCover j) := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
      have hxa := Set.mem_iInter₂.mp hx a (by simp)
      have hxb := Set.mem_iInter₂.mp hx b (by simp)
      have hya := Set.mem_iInter₂.mp hy a (by simp)
      have hyb := Set.mem_iInter₂.mp hy b (by simp)
      cases x with
      | openPt jx =>
        cases y with
        | openPt jy =>
          congr 1
          have hxna : jx ≠ a := by
            rcases hxa with h | ⟨k, hka, hk⟩
            · cases h
            · exact (FinitePseudocircle.openPt.inj hk).symm ▸ hka
          have hxnb : jx ≠ b := by
            rcases hxb with h | ⟨k, hkb, hk⟩
            · cases h
            · exact (FinitePseudocircle.openPt.inj hk).symm ▸ hkb
          have hyna : jy ≠ a := by
            rcases hya with h | ⟨k, hka, hk⟩
            · cases h
            · exact (FinitePseudocircle.openPt.inj hk).symm ▸ hka
          have hynb : jy ≠ b := by
            rcases hyb with h | ⟨k, hkb, hk⟩
            · cases h
            · exact (FinitePseudocircle.openPt.inj hk).symm ▸ hkb
          fin_cases a <;> fin_cases b <;> fin_cases jx <;> fin_cases jy <;> simp_all
        | closedPt _ =>
          rcases hya with h1 | ⟨_, _, h1⟩ <;> rcases hyb with h2 | ⟨_, _, h2⟩
          · exact absurd ((FinitePseudocircle.closedPt.inj h1).symm.trans
              (FinitePseudocircle.closedPt.inj h2)) hab
          · cases h2
          · cases h1
          · cases h1
      | closedPt _ =>
        rcases hxa with h1 | ⟨_, _, h1⟩ <;> rcases hxb with h2 | ⟨_, _, h2⟩
        · exact absurd ((FinitePseudocircle.closedPt.inj h1).symm.trans
            (FinitePseudocircle.closedPt.inj h2)) hab
        · cases h2
        · cases h1
        · cases h1
    have : Nonempty ↥(⋂ j ∈ s, finitePseudocircleCover j) := hne.to_subtype
    infer_instance

private lemma continuous_finitePseudocircle_const {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (g : C(FinitePseudocircle, Y)) (x : FinitePseudocircle) :
    g x = g (.openPt 0) := by
  have hclosed : ∀ z : FinitePseudocircle, ∀ i : Fin 3,
      z ∈ finitePseudocircleCover i → g (.closedPt i) = g z := by
    intro z i hzi
    by_contra hne
    have hopen : IsOpen (g ⁻¹' ({g z}ᶜ)) := isOpen_compl_singleton.preimage g.continuous
    exact (isOpen_finitePseudocircle_iff.mp hopen) i hne hzi rfl
  have hc1 : g (.closedPt 1) = g (.openPt 0) :=
    hclosed (.openPt 0) 1 (Or.inr ⟨0, by decide, rfl⟩)
  have hc2 : g (.closedPt 2) = g (.openPt 0) :=
    hclosed (.openPt 0) 2 (Or.inr ⟨0, by decide, rfl⟩)
  have ho1 : g (.openPt 1) = g (.openPt 0) :=
    (hclosed (.openPt 1) 2 (Or.inr ⟨1, by decide, rfl⟩)).symm.trans hc2
  have hc0 : g (.closedPt 0) = g (.openPt 0) :=
    (hclosed (.openPt 1) 0 (Or.inr ⟨1, by decide, rfl⟩)).trans ho1
  have ho2 : g (.openPt 2) = g (.openPt 0) :=
    (hclosed (.openPt 2) 0 (Or.inr ⟨2, by decide, rfl⟩)).symm.trans hc0
  cases x with
  | openPt j =>
    fin_cases j
    · rfl
    · exact ho1
    · exact ho2
  | closedPt i =>
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2

/-- Counterexample to the unguarded Nerve Lemma (`main.tex:129-131`) without paracompactness /
separation: `finitePseudocircleCover` is a good open cover of `FinitePseudocircle`, yet the
geometric realization of its nerve (`≃ₜ S¹`) is not homotopy equivalent to `FinitePseudocircle`. -/
theorem isEmpty_homotopyEquiv_finitePseudocircle :
    IsEmpty (ContinuousMap.HomotopyEquiv
      (Realization (AbstractSimplicialComplex.nerve finitePseudocircleCover
        finitePseudocircleCover_nonempty))
      FinitePseudocircle) := by
  refine ⟨fun e ↦ ?_⟩
  have hnerve : AbstractSimplicialComplex.nerve finitePseudocircleCover
      finitePseudocircleCover_nonempty = standardSuccSimplexBoundary 1 := by
    ext J
    change J ∈ AbstractSimplicialComplex.nerve finitePseudocircleCover
      finitePseudocircleCover_nonempty ↔ J ∈ standardSuccSimplexBoundary 1
    rw [AbstractSimplicialComplex.mem_nerve_iff, mem_standardSuccSimplexBoundary_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      rw [Finset.ssubset_univ_iff]
      intro hJ
      subst hJ
      cases x with
      | openPt j =>
        rcases Set.mem_iInter₂.mp hx j (Finset.mem_univ j) with h | ⟨k, hkj, hk⟩
        · cases h
        · exact hkj (FinitePseudocircle.openPt.inj hk).symm
      | closedPt i =>
        rcases Set.mem_iInter₂.mp hx (i + 1) (Finset.mem_univ _) with h | ⟨_, _, h⟩
        · have hi : i = i + 1 := FinitePseudocircle.closedPt.inj h
          fin_cases i <;> simp at hi
        · cases h
    · intro hJ
      rw [Finset.ssubset_univ_iff] at hJ
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ∉ J := by
        by_contra hall
        exact hJ (Finset.eq_univ_of_forall fun k ↦ by by_contra hk; exact hall ⟨k, hk⟩)
      exact ⟨.openPt j, Set.mem_iInter₂.mpr fun i hi ↦
        Or.inr ⟨j, fun hji ↦ hj (hji ▸ hi), rfl⟩⟩
  have hcomp_const : e.invFun.comp e.toFun =
      ContinuousMap.const _ (e.invFun (.openPt 0)) :=
    DFunLike.ext _ _ fun x ↦ continuous_finitePseudocircle_const e.invFun (e.toFun x)
  have hcontr_nerve : ContractibleSpace
      (Realization (AbstractSimplicialComplex.nerve finitePseudocircleCover
        finitePseudocircleCover_nonempty)) := by
    refine (contractible_iff_id_nullhomotopic _).mpr ⟨e.invFun (.openPt 0), ?_⟩
    have hsymm := e.left_inv.symm
    rwa [hcomp_const] at hsymm
  have hcontr_bdry : ContractibleSpace (Realization (standardSuccSimplexBoundary 1)) :=
    hnerve ▸ hcontr_nerve
  have hcontr_sphere : ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (realizationStandardSuccSimplexBoundaryHomeomorphSphere 1).symm.contractibleSpace
  exact TauCeti.not_contractibleSpace_sphere hcontr_sphere

/-- Same counterexample stated directly on `coveringNerve finitePseudocircleCover`, matching the
exact conclusion type of `nerve_lemma`. -/
theorem isEmpty_homotopyEquiv_coveringNerve_finitePseudocircle :
    IsEmpty (ContinuousMap.HomotopyEquiv
      (Realization (coveringNerve finitePseudocircleCover))
      FinitePseudocircle) := by
  let fwd : SimplicialMap
      (AbstractSimplicialComplex.nerve finitePseudocircleCover
        finitePseudocircleCover_nonempty).toPreAbstractSimplicialComplex
      (coveringNerve finitePseudocircleCover).toPreAbstractSimplicialComplex :=
    { toFun := fun i ↦ ⟨i, finitePseudocircleCover_nonempty i⟩
      map_face' := fun J hJ ↦ by
        rw [mem_toPreAbstractSimplicialComplex, AbstractSimplicialComplex.mem_nerve_iff] at hJ
        obtain ⟨hJne, x, hx⟩ := hJ
        rw [mem_toPreAbstractSimplicialComplex, mem_coveringNerve_iff]
        refine ⟨hJne.image _, x, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact Set.mem_iInter₂.mp hx i hi }
  let bwd : SimplicialMap
      (coveringNerve finitePseudocircleCover).toPreAbstractSimplicialComplex
      (AbstractSimplicialComplex.nerve finitePseudocircleCover
        finitePseudocircleCover_nonempty).toPreAbstractSimplicialComplex :=
    { toFun := Subtype.val
      map_face' := fun J hJ ↦ by
        rw [mem_toPreAbstractSimplicialComplex, mem_coveringNerve_iff] at hJ
        obtain ⟨hJne, x, hx⟩ := hJ
        rw [mem_toPreAbstractSimplicialComplex, AbstractSimplicialComplex.mem_nerve_iff]
        refine ⟨hJne.image _, x, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact Set.mem_iInter₂.mp hx j hj }
  let hhomeo : Realization (AbstractSimplicialComplex.nerve finitePseudocircleCover
        finitePseudocircleCover_nonempty) ≃ₜ
      Realization (coveringNerve finitePseudocircleCover) :=
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph fwd bwd
      (DFunLike.ext _ _ fun _ ↦ by simp [fwd, bwd])
      (DFunLike.ext _ _ fun _ ↦ by ext; simp [fwd, bwd])
  exact ⟨fun e ↦ isEmpty_homotopyEquiv_finitePseudocircle.false (hhomeo.toHomotopyEquiv.trans e)⟩

/-! ### 2. Index Sets, Covers, and Nerves `N_P`, `N_𝒫`, and `N_A` (`main.tex:146-153`) -/

/-- Ordered pairs `(i, j)` of alternatives in `Fin n` with `i < j` (`1 ≤ i < j ≤ n`). -/
abbrev OrderedPair (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 }

/-- Index set `I_P = {(i, j, x) : 1 ≤ i < j ≤ n, x ∈ {+, -}}` for the cover of linear preferences,
with `true` encoding `+` (`i ≻ j`) and `false` encoding `-` (`j ≻ i`). -/
abbrev PrefVertex (n : ℕ) : Type :=
  OrderedPair n × Bool

/-- Index set `I_𝒫 = {(i, j, σ) : 1 ≤ i < j ≤ n, σ ∈ {+, -}^N}` for the cover of `N`-voter
preference profiles. -/
abbrev ProfileVertex (n N : ℕ) : Type :=
  OrderedPair n × (Fin N → Bool)

/-- Coordinate projection `(i, j, σ) ↦ (i, j, σ l)` from `I_𝒫` to `I_P` (`main.tex:300`). -/
def profileCoordProj {n N : ℕ} (l : Fin N) (v : ProfileVertex n N) : PrefVertex n :=
  (v.1, v.2 l)

@[simp]
theorem profileCoordProj_apply {n N : ℕ} (l : Fin N) (v : ProfileVertex n N) :
    profileCoordProj l v = (v.1, v.2 l) := by
  rfl

theorem profileCoordProj_def {n N : ℕ} (l : Fin N) :
    profileCoordProj (n := n) l = fun v ↦ (v.1, v.2 l) := by
  rfl

/-- Single-voter pairwise comparison set `U_{ij}^+ = {≻ ∈ P : i ≻ j}` (`v.2 = true`) and
`U_{ij}^- = {≻ ∈ P : j ≻ i}` (`v.2 = false`) (`main.tex:146`). -/
def prefCoverSet {n : ℕ} (v : PrefVertex n) : Set (LinearPreference (Fin n)) :=
  if v.2 then { P | P.rel v.1.1.1 v.1.1.2 } else { P | P.rel v.1.1.2 v.1.1.1 }

theorem prefCoverSet_def {n : ℕ} (v : PrefVertex n) :
    prefCoverSet v =
      if v.2 then { P | P.rel v.1.1.1 v.1.1.2 } else { P | P.rel v.1.1.2 v.1.1.1 } := by
  rfl

@[simp]
theorem mem_prefCoverSet_iff {n : ℕ} {v : PrefVertex n} {P : LinearPreference (Fin n)} :
    P ∈ prefCoverSet v ↔
      (if v.2 then P.rel v.1.1.1 v.1.1.2 else P.rel v.1.1.2 v.1.1.1) := by
  rw [prefCoverSet_def]
  cases v.2 <;> simp

/-- Standard ascending preference `0 ≻ 1 ≻ ⋯ ≻ n - 1` on `Fin n`. -/
def stdLinearPreference (n : ℕ) : LinearPreference (Fin n) :=
  LinearPreference.ofRank Fin.val Fin.val_injective

@[simp]
theorem stdLinearPreference_rel_iff {n : ℕ} {i j : Fin n} :
    (stdLinearPreference n).rel i j ↔ i < j := by
  rfl

/-- Descending preference `n - 1 ≻ ⋯ ≻ 1 ≻ 0` on `Fin n`. -/
def revLinearPreference (n : ℕ) : LinearPreference (Fin n) :=
  LinearPreference.ofRank (fun i : Fin n ↦ n - 1 - (i : ℕ)) fun i j h ↦ by
    have hi := i.isLt
    have hj := j.isLt
    dsimp only at h
    apply Fin.ext
    omega

@[simp]
theorem revLinearPreference_rel_iff {n : ℕ} {i j : Fin n} :
    (revLinearPreference n).rel i j ↔ j < i := by
  have hi := i.isLt
  have hj := j.isLt
  change n - 1 - (i : ℕ) < n - 1 - (j : ℕ) ↔ (j : ℕ) < (i : ℕ)
  omega

/-- Every single-voter comparison set `U_{ij}^±` is nonempty (`stdLinearPreference` witnesses `+`,
`revLinearPreference` witnesses `-`). -/
theorem prefCoverSet_nonempty {n : ℕ} (v : PrefVertex n) : (prefCoverSet v).Nonempty := by
  rcases v with ⟨⟨⟨i, j⟩, hij⟩, b⟩
  cases b
  · exact ⟨revLinearPreference n, by simpa using hij⟩
  · exact ⟨stdLinearPreference n, by simpa using hij⟩

/-- For `n ≥ 2`, the sets `U_{ij}^±` cover `LinearPreference (Fin n)` (`main.tex:148`). -/
theorem iUnion_prefCoverSet_eq_univ {n : ℕ} (hn : 2 ≤ n) :
    (⋃ v : PrefVertex n, prefCoverSet v) = Set.univ := by
  ext P
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 < i1 := by
    change (0 : ℕ) < 1
    omega
  have hne01 : (i0 : ℕ) ≠ (i1 : ℕ) := by
    change 0 ≠ 1
    omega
  rcases P.trichotomous i0 i1 with h | h | h
  · exact ⟨(⟨(i0, i1), h01⟩, true), by simpa using h⟩
  · exact absurd (congrArg Fin.val h) hne01
  · exact ⟨(⟨(i0, i1), h01⟩, false), by simpa using h⟩

/-- The nerve `N_P` of the preference covering `{U_{ij}^±}` (`main.tex:148`). -/
def prefNerve (n : ℕ) : AbstractSimplicialComplex (PrefVertex n) :=
  AbstractSimplicialComplex.nerve prefCoverSet prefCoverSet_nonempty

theorem prefNerve_def (n : ℕ) :
    prefNerve n = AbstractSimplicialComplex.nerve prefCoverSet prefCoverSet_nonempty := by
  rfl

@[simp]
theorem mem_prefNerve_iff {n : ℕ} {J : Finset (PrefVertex n)} :
    J ∈ prefNerve n ↔ J.Nonempty ∧ (⋂ v ∈ J, prefCoverSet v).Nonempty := by
  rw [prefNerve_def, AbstractSimplicialComplex.mem_nerve_iff]

/-- Profile comparison set `U_{ij}^σ = {P ∈ 𝒫 : ∀ l, P_l ∈ U_{ij}^{σ_l}}` (`main.tex:151`). -/
def profileCoverSet {n N : ℕ} (v : ProfileVertex n N) : Set (Profile (Fin n) N) :=
  { P | ∀ l : Fin N, P l ∈ prefCoverSet (v.1, v.2 l) }

theorem profileCoverSet_def {n N : ℕ} (v : ProfileVertex n N) :
    profileCoverSet v = { P | ∀ l : Fin N, P l ∈ prefCoverSet (v.1, v.2 l) } := by
  rfl

@[simp]
theorem mem_profileCoverSet_iff {n N : ℕ} {v : ProfileVertex n N} {P : Profile (Fin n) N} :
    P ∈ profileCoverSet v ↔ ∀ l : Fin N, P l ∈ prefCoverSet (v.1, v.2 l) := by
  rw [profileCoverSet_def]
  rfl

/-- Every profile comparison set `U_{ij}^σ` is nonempty. -/
theorem profileCoverSet_nonempty {n N : ℕ} (v : ProfileVertex n N) :
    (profileCoverSet v).Nonempty :=
  ⟨fun l ↦ (prefCoverSet_nonempty (v.1, v.2 l)).some,
    fun l ↦ (prefCoverSet_nonempty (v.1, v.2 l)).some_mem⟩

/-- For `n ≥ 2`, the sets `U_{ij}^σ` cover `Profile (Fin n) N` (`main.tex:151`). -/
theorem iUnion_profileCoverSet_eq_univ {n N : ℕ} (hn : 2 ≤ n) :
    (⋃ v : ProfileVertex n N, profileCoverSet v) = Set.univ := by
  classical
  ext P
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 < i1 := by
    change (0 : ℕ) < 1
    omega
  have hne01 : (i0 : ℕ) ≠ (i1 : ℕ) := by
    change 0 ≠ 1
    omega
  refine ⟨(⟨(i0, i1), h01⟩, fun l ↦ decide ((P l).rel i0 i1)), fun l ↦ ?_⟩
  by_cases h : (P l).rel i0 i1
  · simp [h]
  · have hji : (P l).rel i1 i0 := by
      rcases (P l).trichotomous i0 i1 with hlt | heq | hgt
      · exact absurd hlt h
      · exact absurd (congrArg Fin.val heq) hne01
      · exact hgt
    have hb : decide ((P l).rel i0 i1) = false := decide_eq_false h
    simpa [hb] using hji

/-- The nerve `N_𝒫` of the profile covering `{U_{ij}^σ}` (`main.tex:151`). -/
def profileNerve (n N : ℕ) : AbstractSimplicialComplex (ProfileVertex n N) :=
  AbstractSimplicialComplex.nerve profileCoverSet profileCoverSet_nonempty

theorem profileNerve_def (n N : ℕ) :
    profileNerve n N =
      AbstractSimplicialComplex.nerve profileCoverSet profileCoverSet_nonempty := by
  rfl

@[simp]
theorem mem_profileNerve_iff {n N : ℕ} {J : Finset (ProfileVertex n N)} :
    J ∈ profileNerve n N ↔ J.Nonempty ∧ (⋂ v ∈ J, profileCoverSet v).Nonempty := by
  rw [profileNerve_def, AbstractSimplicialComplex.mem_nerve_iff]

/-- Simplicial coordinate projection `p_l : N_𝒫 → N_P` sending `(i, j, σ) ↦ (i, j, σ_l)`
(`main.tex:300`). -/
def profileProjSimplicialMap {n N : ℕ} (l : Fin N) :
    SimplicialMap (profileNerve n N).toPreAbstractSimplicialComplex
      (prefNerve n).toPreAbstractSimplicialComplex where
  toFun := profileCoordProj l
  map_face' _ hJ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_profileNerve_iff] at hJ
    obtain ⟨hJne, P, hP⟩ := hJ
    rw [mem_toPreAbstractSimplicialComplex, mem_prefNerve_iff]
    refine ⟨hJne.image _, P l, Set.mem_iInter₂.mpr fun w hw ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact Set.mem_iInter₂.mp hP v hv l

@[simp]
theorem profileProjSimplicialMap_apply {n N : ℕ} (l : Fin N) (v : ProfileVertex n N) :
    profileProjSimplicialMap l v = (v.1, v.2 l) := by
  rfl

/-- Outcome cover set `U_i = A \ {a_i}` on `Fin n` (`main.tex:153`). -/
def outcomeCoverSet {n : ℕ} (i : Fin n) : Set (Fin n) :=
  { a : Fin n | a ≠ i }

theorem outcomeCoverSet_def {n : ℕ} (i : Fin n) :
    outcomeCoverSet i = { a : Fin n | a ≠ i } := by
  rfl

@[simp]
theorem mem_outcomeCoverSet_iff {n : ℕ} {i a : Fin n} :
    a ∈ outcomeCoverSet i ↔ a ≠ i := by
  rw [outcomeCoverSet_def]
  rfl

/-- For `n ≥ 2`, each `U_i = A \ {a_i}` is nonempty. -/
theorem outcomeCoverSet_nonempty {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (outcomeCoverSet i).Nonempty := by
  by_cases hi : (i : ℕ) = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hval : (1 : ℕ) = (i : ℕ) := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
    have hval : (0 : ℕ) = (i : ℕ) := congrArg Fin.val h
    omega

/-- For `n ≥ 2`, the sets `U_i = A \ {a_i}` cover `Fin n` (`main.tex:153`). -/
theorem iUnion_outcomeCoverSet_eq_univ {n : ℕ} (hn : 2 ≤ n) :
    (⋃ i : Fin n, outcomeCoverSet i) = Set.univ := by
  ext a
  simp only [Set.mem_iUnion, mem_outcomeCoverSet_iff, Set.mem_univ, iff_true]
  obtain ⟨b, hb⟩ := outcomeCoverSet_nonempty hn a
  exact ⟨b, hb.symm⟩

/-- The nerve `N_A` of the outcome covering `{U_i}_{i ∈ Fin n}` for `n ≥ 2` (`main.tex:153`). -/
def outcomeNerve (n : ℕ) (hn : 2 ≤ n) : AbstractSimplicialComplex (Fin n) :=
  AbstractSimplicialComplex.nerve outcomeCoverSet (outcomeCoverSet_nonempty hn)

theorem outcomeNerve_def (n : ℕ) (hn : 2 ≤ n) :
    outcomeNerve n hn =
      AbstractSimplicialComplex.nerve outcomeCoverSet (outcomeCoverSet_nonempty hn) := by
  rfl

@[simp]
theorem mem_outcomeNerve_iff {n : ℕ} {hn : 2 ≤ n} {J : Finset (Fin n)} :
    J ∈ outcomeNerve n hn ↔ J.Nonempty ∧ J ⊂ Finset.univ := by
  rw [outcomeNerve_def, AbstractSimplicialComplex.mem_nerve_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨a, ha⟩
    rw [Finset.ssubset_univ_iff]
    intro hJ
    have haJ : a ∈ J := hJ ▸ Finset.mem_univ a
    exact (Set.mem_iInter₂.mp ha a haJ) rfl
  · intro hJ
    rw [Finset.ssubset_univ_iff] at hJ
    obtain ⟨a, ha⟩ : ∃ a : Fin n, a ∉ J := by
      by_contra hall
      exact hJ (Finset.eq_univ_of_forall fun x ↦ by by_contra hx; exact hall ⟨x, hx⟩)
    exact ⟨a, Set.mem_iInter₂.mpr fun i hi hia ↦ ha (hia ▸ hi)⟩

/-- Maximal facet `F_x = A \ {x}` of `N_A` corresponding to `⋂_{y ≠ x} U_y = {x}`
(`main.tex:175`). -/
def outcomeFacet {n : ℕ} (x : Fin n) : Finset (Fin n) :=
  Finset.univ.erase x

@[simp]
theorem mem_outcomeFacet_iff {n : ℕ} {x y : Fin n} :
    y ∈ outcomeFacet x ↔ y ≠ x := by
  simp [outcomeFacet]

theorem outcomeFacet_mem_outcomeNerve {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    outcomeFacet x ∈ outcomeNerve n hn := by
  rw [mem_outcomeNerve_iff]
  refine ⟨?_, Finset.erase_ssubset (Finset.mem_univ x)⟩
  obtain ⟨y, hy⟩ := outcomeCoverSet_nonempty hn x
  exact ⟨y, by simpa [outcomeFacet] using hy⟩

/-! ### 3. Main Simplicial Map Lemma (`main.tex:155-160`) -/

/-- Single-voter preference ranking `{i, j}` strictly above all other alternatives, with `i ≻ j`
when `b = true` and `j ≻ i` when `b = false` (`≻^*_l` in `main.tex:159`). -/
private def topPairPreference {n : ℕ} (p : OrderedPair n) (b : Bool) : LinearPreference (Fin n) :=
  if b then
    ((stdLinearPreference n).moveToTop p.1.2).moveToTop p.1.1
  else
    ((stdLinearPreference n).moveToTop p.1.1).moveToTop p.1.2

private lemma topPairPreference_mem_prefCoverSet {n : ℕ} (p : OrderedPair n) (b : Bool) :
    topPairPreference p b ∈ prefCoverSet (p, b) := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  cases b <;> simp [topPairPreference, hne, hne.symm]

private lemma topPairPreference_above_other {n : ℕ} (p : OrderedPair n) (b : Bool)
    {c : Fin n} (hci : c ≠ p.1.1) (hcj : c ≠ p.1.2) :
    (topPairPreference p b).rel p.1.1 c ∧ (topPairPreference p b).rel p.1.2 c := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  cases b <;> simp [topPairPreference, hne, hne.symm, hci, hcj]

/-- Profile `≻^* ∈ U_{ij}^σ` where every voter ranks `i` and `j` above all other alternatives and
orders `i` vs `j` according to `σ` (`main.tex:159`). -/
def topPairProfile {n N : ℕ} (v : ProfileVertex n N) : Profile (Fin n) N :=
  fun l ↦ topPairPreference v.1 (v.2 l)

theorem topPairProfile_mem_profileCoverSet {n N : ℕ} (v : ProfileVertex n N) :
    topPairProfile v ∈ profileCoverSet v :=
  fun l ↦ topPairPreference_mem_prefCoverSet v.1 (v.2 l)

/-- Core dichotomy in the proof of Lemma 2 (`main.tex:159`): if `f` is Maskin monotonic and
unanimous, then on `≻^* = topPairProfile v` we have `f(≻^*) ∈ {i, j}`; moreover:
- if `f(≻^*) = i`, then `f '' U_{ij}^σ ⊆ U_j` (`A \ {j}`);
- if `f(≻^*) = j`, then `f '' U_{ij}^σ ⊆ U_i` (`A \ {i}`). -/
theorem image_profileCoverSet_subset_outcomeCoverSet {n N : ℕ} [NeZero n]
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    (v : ProfileVertex n N) :
    (f (topPairProfile v) = v.1.1.1 ∧ f '' profileCoverSet v ⊆ outcomeCoverSet v.1.1.2) ∨
      (f (topPairProfile v) = v.1.1.2 ∧ f '' profileCoverSet v ⊆ outcomeCoverSet v.1.1.1) := by
  rcases v with ⟨p, σ⟩
  let Pstar := topPairProfile (p, σ)
  have hmem_pair : f Pstar = p.1.1 ∨ f Pstar = p.1.2 := by
    by_contra hnot
    have hne1 : f Pstar ≠ p.1.1 := fun h ↦ hnot (Or.inl h)
    have hne2 : f Pstar ≠ p.1.2 := fun h ↦ hnot (Or.inr h)
    let P2 : Profile (Fin n) N := fun l ↦ (Pstar l).moveToTop p.1.1
    have hP2_top : ∀ l, (P2 l).top = p.1.1 := fun l ↦ LinearPreference.top_moveToTop (Pstar l) p.1.1
    have hfP2_unan : f P2 = p.1.1 := hf_unan P2 p.1.1 hP2_top
    have hfP2_mono : f P2 = f Pstar := by
      refine hf_mono Pstar P2 (f Pstar) rfl fun l b hb ↦ ?_
      have hb_ne : b ≠ p.1.1 := by
        intro hEq
        subst hEq
        have hp1_lt : (Pstar l).rel p.1.1 (f Pstar) :=
          (topPairPreference_above_other p (σ l) hne1 hne2).1
        exact (Pstar l).asymm hb hp1_lt
      exact (Pstar l).rel_moveToTop_of_rel p.1.1 (f Pstar) b hb hb_ne
    exact hne1 (hfP2_mono.symm.trans hfP2_unan)
  have hne12 : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rcases hmem_pair with h1 | h2
  · refine Or.inl ⟨h1, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rw [mem_outcomeCoverSet_iff]
    intro hfP
    have hmono_eq : f Pstar = p.1.2 := by
      refine hf_mono P Pstar p.1.2 hfP fun l b hb ↦ ?_
      by_cases hbi : b = p.1.1
      · subst hbi
        have hPl := hP l
        cases hσ : σ l
        · simp only [hσ, mem_prefCoverSet_iff, Bool.false_eq_true, ↓reduceIte] at hPl
          have hPstar := topPairPreference_mem_prefCoverSet p false
          simpa [Pstar, topPairProfile, hσ] using hPstar
        · simp only [hσ, mem_prefCoverSet_iff, ↓reduceIte] at hPl
          exact absurd hb ((P l).asymm hPl)
      · have hbj : b ≠ p.1.2 := fun hEq ↦ (P l).irrefl _ (hEq ▸ hb)
        exact (topPairPreference_above_other p (σ l) hbi hbj).2
    exact hne12 (h1.symm.trans hmono_eq)
  · refine Or.inr ⟨h2, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rw [mem_outcomeCoverSet_iff]
    intro hfP
    have hmono_eq : f Pstar = p.1.1 := by
      refine hf_mono P Pstar p.1.1 hfP fun l b hb ↦ ?_
      by_cases hbj : b = p.1.2
      · subst hbj
        have hPl := hP l
        cases hσ : σ l
        · simp only [hσ, mem_prefCoverSet_iff, Bool.false_eq_true, ↓reduceIte] at hPl
          exact absurd hb ((P l).asymm hPl)
        · simp only [hσ, mem_prefCoverSet_iff, ↓reduceIte] at hPl
          have hPstar := topPairPreference_mem_prefCoverSet p true
          simpa [Pstar, topPairProfile, hσ] using hPstar
      · have hbi : b ≠ p.1.1 := fun hEq ↦ (P l).irrefl _ (hEq ▸ hb)
        exact (topPairPreference_above_other p (σ l) hbi hbj).1
    exact hne12 (hmono_eq.symm.trans h2)

/-- Vertex action of the induced simplicial map `f^s : N_𝒫 → N_A` (`main.tex:155-160`):
`(i, j, σ) ↦ i` when `f(U_{ij}^σ) ⊆ U_i` (equivalently `f(≻^*) = j`), and `(i, j, σ) ↦ j` when
`f(U_{ij}^σ) ⊆ U_j` (equivalently `f(≻^*) = i`). -/
def inducedVertexMap {n N : ℕ} (f : Profile (Fin n) N → Fin n) (v : ProfileVertex n N) : Fin n :=
  if f (topPairProfile v) = v.1.1.1 then v.1.1.2 else v.1.1.1

theorem inducedVertexMap_def {n N : ℕ} (f : Profile (Fin n) N → Fin n) (v : ProfileVertex n N) :
    inducedVertexMap f v = if f (topPairProfile v) = v.1.1.1 then v.1.1.2 else v.1.1.1 := by
  rfl

@[simp]
theorem inducedVertexMap_eq_snd_of_eq_fst {n N : ℕ} {f : Profile (Fin n) N → Fin n}
    {v : ProfileVertex n N} (h : f (topPairProfile v) = v.1.1.1) :
    inducedVertexMap f v = v.1.1.2 := by
  simp [inducedVertexMap, h]

@[simp]
theorem inducedVertexMap_eq_fst_of_ne_fst {n N : ℕ} {f : Profile (Fin n) N → Fin n}
    {v : ProfileVertex n N} (h : f (topPairProfile v) ≠ v.1.1.1) :
    inducedVertexMap f v = v.1.1.1 := by
  simp [inducedVertexMap, h]

/-- Image inclusion `f '' U_{ij}^σ ⊆ U_{f^s(i, j, σ)}` (`main.tex:159`). -/
theorem image_profileCoverSet_subset_inducedVertexMap {n N : ℕ} [NeZero n]
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    (v : ProfileVertex n N) :
    f '' profileCoverSet v ⊆ outcomeCoverSet (inducedVertexMap f v) := by
  rcases image_profileCoverSet_subset_outcomeCoverSet hf_mono hf_unan v with ⟨h1, hsub⟩ | ⟨h2, hsub⟩
  · simpa [inducedVertexMap, h1] using hsub
  · have hne : f (topPairProfile v) ≠ v.1.1.1 := by
      rw [h2]
      exact (ne_of_lt v.1.2).symm
    simpa [inducedVertexMap, hne] using hsub

/-- Uniqueness of the cover-set target in `{i, j}`: `f '' U_{ij}^σ` cannot lie in both `U_i` and
`U_j` simultaneously because `f(≻^*) ∈ {i, j}` (`main.tex:159`). -/
theorem not_subset_both_outcomeCoverSet {n N : ℕ} [NeZero n]
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    (v : ProfileVertex n N) :
    ¬ (f '' profileCoverSet v ⊆ outcomeCoverSet v.1.1.1 ∧
        f '' profileCoverSet v ⊆ outcomeCoverSet v.1.1.2) := by
  rintro ⟨hsub1, hsub2⟩
  have hmem : f (topPairProfile v) ∈ f '' profileCoverSet v :=
    ⟨topPairProfile v, topPairProfile_mem_profileCoverSet v, rfl⟩
  rcases image_profileCoverSet_subset_outcomeCoverSet hf_mono hf_unan v with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hsub1 hmem h1
  · exact hsub2 hmem h2

/-- First branch of `f^s` (`main.tex:156`): if `f '' U_{ij}^σ ⊆ U_i`, then `f^s(i, j, σ) = i`. -/
theorem inducedVertexMap_eq_fst_of_subset {n N : ℕ}
    {f : Profile (Fin n) N → Fin n} {v : ProfileVertex n N}
    (hsub : f '' profileCoverSet v ⊆ outcomeCoverSet v.1.1.1) :
    inducedVertexMap f v = v.1.1.1 := by
  have hne : f (topPairProfile v) ≠ v.1.1.1 :=
    hsub ⟨topPairProfile v, topPairProfile_mem_profileCoverSet v, rfl⟩
  exact inducedVertexMap_eq_fst_of_ne_fst hne

/-- Second branch of `f^s` (`main.tex:156`): if `f` is Maskin monotonic and unanimous and
`f '' U_{ij}^σ ⊆ U_j`, then `f^s(i, j, σ) = j`. -/
theorem inducedVertexMap_eq_snd_of_subset {n N : ℕ} [NeZero n]
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    {v : ProfileVertex n N} (hsub : f '' profileCoverSet v ⊆ outcomeCoverSet v.1.1.2) :
    inducedVertexMap f v = v.1.1.2 := by
  rcases image_profileCoverSet_subset_outcomeCoverSet hf_mono hf_unan v with ⟨h1, _⟩ | ⟨_, hsub1⟩
  · exact inducedVertexMap_eq_snd_of_eq_fst h1
  · exact absurd ⟨hsub1, hsub⟩ (not_subset_both_outcomeCoverSet hf_mono hf_unan v)

/-- **Lemma** (`main.tex:155-160`): If `f` is Maskin
monotonic and unanimous, it induces a well-defined simplicial map `f^s : N_𝒫 → N_A`. -/
def inducedSimplicialMap {n N : ℕ} [NeZero n] (hn : 2 ≤ n) (f : Profile (Fin n) N → Fin n)
    (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f) :
    SimplicialMap (profileNerve n N).toPreAbstractSimplicialComplex
      (outcomeNerve n hn).toPreAbstractSimplicialComplex where
  toFun := inducedVertexMap f
  map_face' _ hJ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_profileNerve_iff] at hJ
    obtain ⟨hJne, P, hP⟩ := hJ
    rw [mem_toPreAbstractSimplicialComplex, outcomeNerve_def,
      AbstractSimplicialComplex.mem_nerve_iff]
    refine ⟨hJne.image _, f P, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    exact image_profileCoverSet_subset_inducedVertexMap hf_mono hf_unan v
      ⟨P, Set.mem_iInter₂.mp hP v hv, rfl⟩

@[simp]
theorem inducedSimplicialMap_apply {n N : ℕ} [NeZero n] (hn : 2 ≤ n)
    (f : Profile (Fin n) N → Fin n) (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    (v : ProfileVertex n N) :
    inducedSimplicialMap hn f hf_mono hf_unan v = inducedVertexMap f v := by
  rfl

/-- Continuous geometric realization map `|N_𝒫| → |N_A|` induced by a monotonic and unanimous
social choice function (`main.tex:162`). -/
def inducedRealizationMap {n N : ℕ} [NeZero n] (hn : 2 ≤ n) (f : Profile (Fin n) N → Fin n)
    (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f) :
    C(Realization (profileNerve n N), Realization (outcomeNerve n hn)) :=
  (inducedSimplicialMap hn f hf_mono hf_unan).realizationMap

/-! ### 4. Topology of `N_A` (`main.tex:167-173`) -/

/-- Exact identity of abstract simplicial complexes: for `n = d + 2`, the outcome nerve `N_A` is
literally equal to the boundary `standardSuccSimplexBoundary d` of the standard `(n - 1)`-simplex
(`main.tex:172`). -/
theorem outcomeNerve_eq_standardSuccSimplexBoundary (d : ℕ) :
    outcomeNerve (d + 2) (by omega) = standardSuccSimplexBoundary d := by
  ext J
  change J ∈ outcomeNerve (d + 2) (by omega) ↔ J ∈ standardSuccSimplexBoundary d
  rw [mem_outcomeNerve_iff, mem_standardSuccSimplexBoundary_iff]

/-- Simplicial Complex relabeling map along `Fin.cast` between `outcomeNerve n hn` and
`standardSuccSimplexBoundary (n - 2)`. -/
def outcomeNerveToStandardBoundary {n : ℕ} (hn : 2 ≤ n) :
    SimplicialMap (outcomeNerve n hn).toPreAbstractSimplicialComplex
      (standardSuccSimplexBoundary (n - 2)).toPreAbstractSimplicialComplex where
  toFun := Fin.cast (by omega)
  map_face' J hJ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_outcomeNerve_iff] at hJ
    obtain ⟨hJne, hJsub⟩ := hJ
    rw [mem_toPreAbstractSimplicialComplex, mem_standardSuccSimplexBoundary_iff]
    refine ⟨hJne.image _, ?_⟩
    rw [Finset.ssubset_univ_iff] at hJsub ⊢
    intro hEq
    refine hJsub (Finset.eq_univ_of_forall fun x ↦ ?_)
    have hx : Fin.cast (by omega : n = n - 2 + 2) x ∈ J.image (Fin.cast (by omega)) :=
      hEq ▸ Finset.mem_univ _
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    have hxy : y = x := (Fin.cast_injective _) hyx
    exact hxy ▸ hy

/-- Inverse simplicial map from `standardSuccSimplexBoundary (n - 2)` to `outcomeNerve n hn`. -/
def standardBoundaryToOutcomeNerve {n : ℕ} (hn : 2 ≤ n) :
    SimplicialMap (standardSuccSimplexBoundary (n - 2)).toPreAbstractSimplicialComplex
      (outcomeNerve n hn).toPreAbstractSimplicialComplex where
  toFun := Fin.cast (by omega)
  map_face' J hJ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_standardSuccSimplexBoundary_iff] at hJ
    obtain ⟨hJne, hJsub⟩ := hJ
    rw [mem_toPreAbstractSimplicialComplex, mem_outcomeNerve_iff]
    refine ⟨hJne.image _, ?_⟩
    rw [Finset.ssubset_univ_iff] at hJsub ⊢
    intro hEq
    refine hJsub (Finset.eq_univ_of_forall fun x ↦ ?_)
    have hx : Fin.cast (by omega : n - 2 + 2 = n) x ∈ J.image (Fin.cast (by omega)) :=
      hEq ▸ Finset.mem_univ _
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    have hxy : y = x := (Fin.cast_injective _) hyx
    exact hxy ▸ hy

@[simp]
theorem outcomeNerveToStandardBoundary_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    outcomeNerveToStandardBoundary hn i = Fin.cast (by omega) i := by
  rfl

@[simp]
theorem standardBoundaryToOutcomeNerve_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2 + 2)) :
    standardBoundaryToOutcomeNerve hn i = Fin.cast (by omega) i := by
  rfl

/-- Homeomorphism between the geometric realization of `N_A` and that of
`standardSuccSimplexBoundary (n - 2)`. -/
def outcomeNerveRealizationHomeomorphStandardBoundary {n : ℕ} (hn : 2 ≤ n) :
    Realization (outcomeNerve n hn) ≃ₜ Realization (standardSuccSimplexBoundary (n - 2)) :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (outcomeNerveToStandardBoundary hn)
    (standardBoundaryToOutcomeNerve hn)
    (DFunLike.ext _ _ fun x ↦ by simp)
    (DFunLike.ext _ _ fun x ↦ by simp)

/-- Homeomorphism between the geometric realization of `N_A` (for `n ≥ 2` alternatives) and the
unit `(n - 2)`-sphere `S^{n - 2} ⊆ ℝ^{n - 1}` (`main.tex:167-173`). -/
def outcomeNerveHomeomorphSphere {n : ℕ} (hn : 2 ≤ n) :
    Realization (outcomeNerve n hn) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 :=
  (outcomeNerveRealizationHomeomorphStandardBoundary hn).trans
    ((realizationStandardSuccSimplexBoundaryHomeomorphSphere (n - 2)).trans
      (TauCeti.sphereHomeomorphOfFinrankEq (by simp; omega)))

/-- **Lemma** (`main.tex:167-169`): For `n ≥ 2` (in particular `n ≥ 3`), the outcome simplicial
complex `N_A` is homotopy equivalent to the `(n - 2)`-sphere. -/
def outcomeNerveHomotopyEquivSphere {n : ℕ} (hn : 2 ≤ n) :
    ContinuousMap.HomotopyEquiv (Realization (outcomeNerve n hn))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :=
  (outcomeNerveHomeomorphSphere hn).toHomotopyEquiv

@[simp]
theorem outcomeNerveHomotopyEquivSphere_symm_symm {n : ℕ} (hn : 2 ≤ n) :
    (outcomeNerveHomotopyEquivSphere hn).symm.symm = outcomeNerveHomotopyEquivSphere hn := by
  rfl

end Papers.arxiv_2309_03123
