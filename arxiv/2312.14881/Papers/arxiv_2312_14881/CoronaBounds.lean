module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MacKenzie Carr, Eun-Kyung Cho, Nicholas
   Crawford, Vesna Iršič, Leilani Pai, Rebecca Robinson, "On the interval coloring impropriety
   of graphs", arXiv:2312.14881, https://arxiv.org/abs/2312.14881. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.IntervalEdgeColoring.ImproprietyBounds
public import PaperLib.Combinatorics.SimpleGraph.KTree

import Papers.arxiv_2312_14881.Defs
import Papers.arxiv_2312_14881.Preliminaries

/-!
# General Corona Product Bounds, Attainment on `C_3 ⊙ P_2`, and Open Questions (`arXiv:2312.14881`)

Formalizes the general corona product extension, order/degree upper bounds, sharp attainment
witness `C_3 ⊙ P_2`, and open problem predicates from Sections 6--7
(`May_30_Interval_Coloring.tex:1144-1300`) of `arXiv:2312.14881v1`:
- Universal-vertex graph model `unitCorona H` isomorphic to `(⊤ : SimpleGraph (Fin 1)).corona H`,
- General extension `μ_int(G ⊙ H) ≤ max(μ_int(K_1 ⊙ H), μ_int(G))`
  (`May_30_Interval_Coloring.tex:1144-1152`),
- General corona upper bound `μ_int(G ⊙ H) ≤ max(μ_int(G), |V(H)|)`,
- Improved corona upper bound `μ_int(G ⊙ H) ≤ max(μ_int(G), ⌈|V(H)| / 3⌉, Δ(H) + 1)` for
  `|V(H)| ≥ 3`,
- Sharp attainment example `μ_int(C_3 ⊙ P_2) = 2`,
- Open problem `Prop` definitions from Sections 6 and 7.

## Source correspondence

Corresponds to Sections 6--7 (`May_30_Interval_Coloring.tex:1144-1300`) of `arXiv:2312.14881v1`:
- Universal-vertex corona gluing (`May_30_Interval_Coloring.tex:1144-1152`):
  `unitCorona`, `coronaFinOneIsoUnitCorona`, `intervalColoringImpropriety_corona_le_max`.
- `\label{thm: corona upper bound}` (`May_30_Interval_Coloring.tex:1225-1238`):
  `intervalColoringImpropriety_unitCorona_le_natCard`,
  `intervalColoringImpropriety_corona_le_max_card`.
- `\label{thm:cor_gen_3}` (`May_30_Interval_Coloring.tex:1245-1263`):
  `intervalColoringImpropriety_corona_le_max_ceil_third`.
- `\label{ex:corona}` (`May_30_Interval_Coloring.tex:1156-1198`):
  `not_isIntervalColorable_cycleThree_corona_pathTwo`,
  `intervalColoringImpropriety_cycleThree_corona_pathTwo`.
- Open questions (`May_30_Interval_Coloring.tex:1267-1300`):
  `CoronaImproprietyQuestion`, `KTreeBoundedImproprietyQuestion`,
  `IsTwoDegenerate`, `TwoDegenerateImproprietyQuestion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

/-! ### Universal-vertex model `unitCorona` and general `K_1 ⊙ H → G ⊙ H` extension -/

section CoronaExtension

/-- Graph obtained from `H` by adjoining a universal vertex `none` on `Option W`, modeling
`K_1 ⊙ H`. -/
@[expose] def unitCorona {W : Type*} (H : SimpleGraph W) : SimpleGraph (Option W) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some w₁, some w₂ => H.Adj w₁ w₂
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact h
    · exact H.loopless.irrefl _ h⟩

private lemma unitCorona_adj_none_some {W : Type*} (H : SimpleGraph W) (w : W) :
    (unitCorona H).Adj none (some w) :=
  trivial

private lemma unitCorona_adj_some_none {W : Type*} (H : SimpleGraph W) (w : W) :
    (unitCorona H).Adj (some w) none :=
  trivial

/-- Canonical graph isomorphism between `(⊤ : SimpleGraph (Fin 1)).corona H` and `unitCorona H`. -/
@[expose] def coronaFinOneIsoUnitCorona {W : Type*} (H : SimpleGraph W) :
    (⊤ : SimpleGraph (Fin 1)).corona H ≃g unitCorona H where
  toFun
    | .inl _ => none
    | .inr p => some p.2
  invFun
    | none => .inl 0
    | some w => .inr (0, w)
  left_inv
    | .inl u => congrArg Sum.inl (Subsingleton.elim 0 u)
    | .inr ⟨u, w⟩ => congrArg Sum.inr (Prod.ext (Subsingleton.elim 0 u) rfl)
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
    · simp [unitCorona, Subsingleton.elim u v]
    · simp [unitCorona, Subsingleton.elim u v]
    · simp [unitCorona, Subsingleton.elim u v]
    · simp [unitCorona, Subsingleton.elim u v]

private def coronaEmptyRightIso {V W : Type*} [IsEmpty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.corona H ≃g G where
  toFun
    | .inl u => u
    | .inr p => IsEmpty.elim ‹IsEmpty W› p.2
  invFun := Sum.inl
  left_inv
    | .inl _ => rfl
    | .inr p => IsEmpty.elim ‹IsEmpty W› p.2
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | p
    · rcases y with v | q
      · rfl
      · exact IsEmpty.elim ‹IsEmpty W› q.2
    · exact IsEmpty.elim ‹IsEmpty W› p.2

private noncomputable def coronaGlueColoring {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (CG : G.EdgeLabeling ℕ) (CH : (unitCorona H).EdgeLabeling ℕ) (shift : V → ℕ) :
    (G.corona H).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun x y h ↦ match x, y, h with
      | .inl u, .inl v, huv => CG.get u v huv
      | .inl u, .inr p, _ => CH.get none (some p.2) (unitCorona_adj_none_some H p.2) + shift u
      | .inr p, .inl v, _ => CH.get (some p.2) none (unitCorona_adj_some_none H p.2) + shift v
      | .inr p, .inr q, hpq => CH.get (some p.2) (some q.2) hpq.2 + shift p.1)
    (fun x y h ↦ by
      rcases x with u | ⟨u, w₁⟩ <;> rcases y with v | ⟨v, w₂⟩
      · exact CG.get_comm u v h.symm
      · exact congrArg (· + shift u)
          (CH.get_comm none (some w₂) (unitCorona_adj_some_none H w₂))
      · exact congrArg (· + shift v)
          (CH.get_comm (some w₁) none (unitCorona_adj_none_some H w₁))
      · have huv : u = v := h.1
        subst huv
        exact congrArg (· + shift u) (CH.get_comm (some w₁) (some w₂) h.2.symm))

/-- General universal-vertex extension for corona products: for any finite graphs `G` and `H`,
`(G.corona H).intervalColoringImpropriety ≤`
`max ((⊤ : SimpleGraph (Fin 1)).corona H).intervalColoringImpropriety`
`G.intervalColoringImpropriety`. -/
theorem intervalColoringImpropriety_corona_le_max {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).intervalColoringImpropriety ≤
      max ((⊤ : SimpleGraph (Fin 1)).corona H).intervalColoringImpropriety
        G.intervalColoringImpropriety := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype (Option W) := Fintype.ofFinite (Option W)
  by_cases hemp : IsEmpty W
  · rw [(coronaEmptyRightIso G H).intervalColoringImpropriety_eq]
    exact le_max_right _ _
  have hW_ne : Nonempty W := not_isEmpty_iff.mp hemp
  obtain ⟨w₀⟩ := hW_ne
  let k := max ((⊤ : SimpleGraph (Fin 1)).corona H).intervalColoringImpropriety
    G.intervalColoringImpropriety
  have hUH_le : (unitCorona H).intervalColoringImpropriety ≤ k := by
    rw [← (coronaFinOneIsoUnitCorona H).intervalColoringImpropriety_eq]
    exact le_max_left _ _
  obtain ⟨CH, hCH⟩ := ((unitCorona H).intervalColoringImpropriety_le_iff k).mp hUH_le
  obtain ⟨CG₀, hCG₀⟩ := (G.intervalColoringImpropriety_le_iff k).mp (le_max_right _ _)
  let m₀ := CH.minIncidentColor none
  let CG := CG₀.compRight (· + m₀)
  have hCG : G.IsImproperIntervalColoring k CG := hCG₀.compRight_add m₀
  have hnone_iso : ¬ (unitCorona H).IsIsolated none := fun h ↦ h (some w₀) trivial
  have hCH_none_icc := incidentColorSet_eq_Icc_of_finite hCH hnone_iso
  have hm₀_le_CG : ∀ u : V, ¬ G.IsIsolated u → m₀ ≤ CG.maxIncidentColor u := by
    intro u hu
    have hu_icc := incidentColorSet_eq_Icc_of_finite hCG hu
    obtain ⟨v, huv⟩ : ∃ v, G.Adj u v := by
      by_contra hall; push Not at hall; exact hu hall
    obtain ⟨_, hmem_hi⟩ := Set.mem_Icc.mp (hu_icc ▸ CG.mem_incidentColorSet_of_adj huv)
    have hge : m₀ ≤ CG.get u v huv := by
      change m₀ ≤ CG₀.get u v huv + m₀
      omega
    exact hge.trans hmem_hi
  let shift : V → ℕ := fun u ↦
    if ¬ G.IsIsolated u then CG.maxIncidentColor u + 1 - m₀ else 0
  let C := coronaGlueColoring CG CH shift
  refine intervalColoringImpropriety_le (C := C) ⟨fun x ↦ ?_, fun x c ↦ ?_⟩
  · rcases x with u | ⟨u, w⟩
    · by_cases hiso : G.IsIsolated u
      · have hshift0 : shift u = 0 := by simp [shift, hiso]
        have hset : C.incidentColorSet (.inl u) = CH.incidentColorSet none := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff]
          constructor
          · rintro ⟨v | ⟨v, z⟩, hadj, rfl⟩
            · exact False.elim (hiso v hadj)
            · have huv : u = v := hadj
              subst huv
              refine ⟨some z, unitCorona_adj_none_some H z, ?_⟩
              change CH.get none (some z) (unitCorona_adj_none_some H z) =
                CH.get none (some z) (unitCorona_adj_none_some H z) + shift u
              omega
          · rintro ⟨_ | z, hadj, rfl⟩
            · exact False.elim hadj
            · refine ⟨.inr (u, z), rfl, ?_⟩
              change CH.get none (some z) (unitCorona_adj_none_some H z) + shift u =
                CH.get none (some z) (unitCorona_adj_none_some H z)
              omega
        rw [hset]
        exact hCH.ordConnected_incidentColorSet none
      · have hshift_eq : shift u = CG.maxIncidentColor u + 1 - m₀ := by simp [shift, hiso]
        have hm₀_u : m₀ ≤ CG.maxIncidentColor u := hm₀_le_CG u hiso
        have hu_icc := incidentColorSet_eq_Icc_of_finite hCG hiso
        have hset : C.incidentColorSet (.inl u) =
            Set.Icc (CG.minIncidentColor u) (CH.maxIncidentColor none + shift u) := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
          constructor
          · rintro ⟨v | ⟨v, z⟩, hadj, rfl⟩
            · obtain ⟨hmem_lo, hmem_hi⟩ :=
                Set.mem_Icc.mp (hu_icc ▸ CG.mem_incidentColorSet_of_adj hadj)
              have hm_le_M :=
                CH.minIncidentColor_le_maxIncidentColor (CH.finite_incidentColorSet none)
              change CG.minIncidentColor u ≤ CG.get u v hadj ∧
                CG.get u v hadj ≤ CH.maxIncidentColor none + shift u
              dsimp only [m₀] at hshift_eq hm₀_u
              omega
            · have huv : u = v := hadj
              subst huv
              obtain ⟨hmem_lo, hmem_hi⟩ := Set.mem_Icc.mp
                (hCH_none_icc ▸ CH.mem_incidentColorSet_of_adj (unitCorona_adj_none_some H z))
              have hmin_le :=
                CG.minIncidentColor_le_maxIncidentColor (CG.finite_incidentColorSet u)
              change CG.minIncidentColor u ≤
                  CH.get none (some z) (unitCorona_adj_none_some H z) + shift u ∧
                CH.get none (some z) (unitCorona_adj_none_some H z) + shift u ≤
                  CH.maxIncidentColor none + shift u
              dsimp only [m₀] at hshift_eq hm₀_u hmem_lo
              omega
          · rintro ⟨hlo, hhi⟩
            by_cases hbase : c ≤ CG.maxIncidentColor u
            · have hmem : c ∈ CG.incidentColorSet u := by
                rw [hu_icc]
                exact ⟨hlo, hbase⟩
              obtain ⟨v, huv, hcv⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
              exact ⟨.inl v, huv, hcv⟩
            · have hmem : c - shift u ∈ CH.incidentColorSet none := by
                rw [hCH_none_icc]
                dsimp only [m₀] at hshift_eq hm₀_u ⊢
                exact ⟨by omega, by omega⟩
              obtain ⟨_ | z, hz, hcz⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
              · exact False.elim hz
              · refine ⟨.inr (u, z), rfl, ?_⟩
                change CH.get none (some z) (unitCorona_adj_none_some H z) + shift u = c
                omega
        rw [hset]
        exact Set.ordConnected_Icc
    · have hset : C.incidentColorSet (.inr (u, w)) =
          (· + shift u) '' CH.incidentColorSet (some w) := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image]
        constructor
        · rintro ⟨v | ⟨v, z⟩, hadj, rfl⟩
          · have huv : u = v := hadj
            subst huv
            exact ⟨CH.get (some w) none (unitCorona_adj_some_none H w),
              ⟨none, unitCorona_adj_some_none H w, rfl⟩, rfl⟩
          · have huv : u = v := hadj.1
            subst huv
            exact ⟨CH.get (some w) (some z) hadj.2, ⟨some z, hadj.2, rfl⟩, rfl⟩
        · rintro ⟨c₀, ⟨_ | z, hadj, rfl⟩, rfl⟩
          · exact ⟨.inl u, rfl, rfl⟩
          · exact ⟨.inr (u, z), ⟨rfl, hadj⟩, rfl⟩
      rw [hset, Set.ordConnected_def]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
      change a + shift u ≤ z at hza
      change z ≤ b + shift u at hzb
      exact ⟨z - shift u, (hCH.ordConnected_incidentColorSet (some w)).out ha hb
        ⟨by omega, by omega⟩, by dsimp only; omega⟩
  · refine ⟨C.finite_incidentColorNeighbors_of_finite x c, ?_⟩
    rcases x with u | ⟨u, w⟩
    · by_cases hiso : G.IsIsolated u
      · have hshift0 : shift u = 0 := by simp [shift, hiso]
        have hsub : C.incidentColorNeighbors (.inl u) c ⊆
            (fun o : Option W ↦ match o with
              | none => .inl u
              | some z => .inr (u, z)) '' CH.incidentColorNeighbors none c := by
          rintro (v | ⟨v, z⟩) hz
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim (hiso v hadj)
          · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have huv : u = v := hadj
            subst huv
            refine ⟨some z, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
              ⟨unitCorona_adj_none_some H z, ?_⟩, rfl⟩
            change CH.get none (some z) (unitCorona_adj_none_some H z) + shift u = c at hcz
            omega
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_image_le (Set.toFinite _)).trans
            (hCH.ncard_incidentColorNeighbors_le none c))
      · have hshift_eq : shift u = CG.maxIncidentColor u + 1 - m₀ := by simp [shift, hiso]
        have hm₀_u : m₀ ≤ CG.maxIncidentColor u := hm₀_le_CG u hiso
        have hu_icc := incidentColorSet_eq_Icc_of_finite hCG hiso
        by_cases hbase : c ≤ CG.maxIncidentColor u
        · have hsub : C.incidentColorNeighbors (.inl u) c ⊆
              Sum.inl '' CG.incidentColorNeighbors u c := by
            rintro (v | ⟨v, z⟩) hz
            · obtain ⟨hadj, hcv⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
              exact ⟨v, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hadj, hcv⟩, rfl⟩
            · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
              have huv : u = v := hadj
              subst huv
              obtain ⟨hmem_lo, _⟩ := Set.mem_Icc.mp
                (hCH_none_icc ▸ CH.mem_incidentColorSet_of_adj (unitCorona_adj_none_some H z))
              change CH.get none (some z) (unitCorona_adj_none_some H z) + shift u = c at hcz
              dsimp only [m₀] at hshift_eq hm₀_u hmem_lo
              omega
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            ((Set.ncard_image_le (Set.toFinite _)).trans
              (hCG.ncard_incidentColorNeighbors_le u c))
        · have hsub : C.incidentColorNeighbors (.inl u) c ⊆
              (fun o : Option W ↦ match o with
                | none => .inl u
                | some z => .inr (u, z)) '' CH.incidentColorNeighbors none (c - shift u) := by
            rintro (v | ⟨v, z⟩) hz
            · obtain ⟨hadj, hcv⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
              obtain ⟨_, hmem_hi⟩ :=
                Set.mem_Icc.mp (hu_icc ▸ CG.mem_incidentColorSet_of_adj hadj)
              change CG.get u v hadj = c at hcv
              omega
            · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
              have huv : u = v := hadj
              subst huv
              change CH.get none (some z) (unitCorona_adj_none_some H z) + shift u = c at hcz
              refine ⟨some z, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
                ⟨unitCorona_adj_none_some H z, ?_⟩, rfl⟩
              omega
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            ((Set.ncard_image_le (Set.toFinite _)).trans
              (hCH.ncard_incidentColorNeighbors_le none (c - shift u)))
    · by_cases hcs : shift u ≤ c
      · have hsub : C.incidentColorNeighbors (.inr (u, w)) c ⊆
            (fun o : Option W ↦ match o with
              | none => .inl u
              | some z => .inr (u, z)) '' CH.incidentColorNeighbors (some w) (c - shift u) := by
          rintro (v | ⟨v, z⟩) hz
          · obtain ⟨hadj, hcv⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have huv : u = v := hadj
            subst huv
            change CH.get (some w) none (unitCorona_adj_some_none H w) + shift u = c at hcv
            exact ⟨none, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr
              ⟨unitCorona_adj_some_none H w, by omega⟩, rfl⟩
          · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have huv : u = v := hadj.1
            subst huv
            change CH.get (some w) (some z) hadj.2 + shift u = c at hcz
            exact ⟨some z, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hadj.2, by omega⟩, rfl⟩
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_image_le (Set.toFinite _)).trans
            (hCH.ncard_incidentColorNeighbors_le (some w) (c - shift u)))
      · have hemp_nb : C.incidentColorNeighbors (.inr (u, w)) c = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro (v | ⟨v, z⟩) hz
          · obtain ⟨hadj, hcv⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have huv : u = v := hadj
            subst huv
            change CH.get (some w) none (unitCorona_adj_some_none H w) + shift u = c at hcv
            omega
          · obtain ⟨hadj, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            have huv : u = v := hadj.1
            subst huv
            change CH.get (some w) (some z) hadj.2 + shift u = c at hcz
            omega
        rw [hemp_nb, Set.ncard_empty]
        exact Nat.zero_le k

end CoronaExtension

/-! ### General corona upper bounds (`|V(H)|` and `|V(H)| ≥ 3`) -/

section GeneralCoronaBounds

private def unitCoronaCardColor {W : Type*} : Option W → Option W → ℕ
  | none, _ => 1
  | _, none => 1
  | some _, some _ => 2

/-- For any finite simple graph `H` on `W`, `(unitCorona H).intervalColoringImpropriety ≤`
`Nat.card W`. -/
theorem intervalColoringImpropriety_unitCorona_le_natCard {W : Type*} [Finite W]
    (H : SimpleGraph W) :
    (unitCorona H).intervalColoringImpropriety ≤ Nat.card W := by
  by_cases hemp : IsEmpty W
  · have hbot : unitCorona H = ⊥ := by
      ext a b
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some w => exact IsEmpty.elim hemp w
      | some w => exact IsEmpty.elim hemp w
    rw [hbot, intervalColoringImpropriety_bot]
    exact Nat.zero_le _
  have hne : Nonempty W := not_isEmpty_iff.mp hemp
  have hpos : 1 ≤ Nat.card W := Nat.card_pos_iff.mpr ⟨hne, inferInstance⟩
  let C : (unitCorona H).EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun a b _ ↦ unitCoronaCardColor a b)
      (fun a b _ ↦ by cases a <;> cases b <;> rfl)
  refine intervalColoringImpropriety_le (C := C) ⟨fun x ↦ ?_, fun x c ↦ ?_⟩
  · cases x with
    | none =>
      have hset : C.incidentColorSet none = {1} := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨y, hy, heq⟩ ↦ ?_, fun hc ↦ ?_⟩
        · cases y with
          | none => exact False.elim hy
          | some _ => exact heq.symm
        · obtain ⟨w₀⟩ := hne
          exact ⟨some w₀, trivial, hc.symm⟩
      rw [hset]
      exact Set.ordConnected_singleton
    | some w =>
      by_cases hw_iso : H.IsIsolated w
      · have hset : C.incidentColorSet (some w) = {1} := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨y, hy, heq⟩ ↦ ?_, fun hc ↦ ⟨none, trivial, hc.symm⟩⟩
          cases y with
          | none => exact heq.symm
          | some z => exact False.elim (hw_iso z hy)
        rw [hset]
        exact Set.ordConnected_singleton
      · have hset : C.incidentColorSet (some w) = Set.Icc 1 2 := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
          constructor
          · rintro ⟨_ | _, _, rfl⟩
            · change 1 ≤ 1 ∧ 1 ≤ 2
              exact ⟨by decide, by decide⟩
            · change 1 ≤ 2 ∧ 2 ≤ 2
              exact ⟨by decide, by decide⟩
          · intro hc
            rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
            · exact ⟨none, trivial, rfl⟩
            · obtain ⟨z, hwz⟩ : ∃ z, H.Adj w z := by
                by_contra hall; push Not at hall; exact hw_iso hall
              exact ⟨some z, hwz, rfl⟩
        rw [hset]
        exact Set.ordConnected_Icc
  · refine ⟨C.finite_incidentColorNeighbors_of_finite x c, ?_⟩
    cases x with
    | none =>
      have hsub : C.incidentColorNeighbors none c ⊆ Option.some '' (Set.univ : Set W) := by
        rintro (_ | z) hz
        · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
          exact False.elim hadj
        · exact ⟨z, Set.mem_univ z, rfl⟩
      calc
        (C.incidentColorNeighbors none c).ncard
            ≤ (Option.some '' (Set.univ : Set W)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = (Set.univ : Set W).ncard :=
              Set.ncard_image_of_injective _ (Option.some_injective W)
        _ = Nat.card W := Set.ncard_univ W
    | some w =>
      by_cases hc1 : c = 1
      · subst hc1
        have hsub : C.incidentColorNeighbors (some w) 1 ⊆ ({none} : Set (Option W)) := by
          rintro (_ | z) hz
          · rfl
          · obtain ⟨_, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change 2 = 1 at hcz
            omega
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp [hpos])
      · have hsub : C.incidentColorNeighbors (some w) c ⊆
            Option.some '' {z : W | z ≠ w} := by
          rintro (_ | z) hz
          · obtain ⟨_, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change 1 = c at hcz
            omega
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact ⟨z, (H.ne_of_adj hadj).symm, rfl⟩
        have hc_lt : ({z : W | z ≠ w} : Set W).ncard ≤ Nat.card W := by
          rw [← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        calc
          (C.incidentColorNeighbors (some w) c).ncard
              ≤ (Option.some '' {z : W | z ≠ w}).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = ({z : W | z ≠ w} : Set W).ncard :=
                Set.ncard_image_of_injective _ (Option.some_injective W)
          _ ≤ Nat.card W := hc_lt

/-- **General Corona Order Upper Bound**: for any finite simple graphs `G` and `H`,
`(G.corona H).intervalColoringImpropriety ≤ max G.intervalColoringImpropriety (Fintype.card W)`. -/
theorem intervalColoringImpropriety_corona_le_max_card {V W : Type*} [Finite V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).intervalColoringImpropriety ≤
      max G.intervalColoringImpropriety (Fintype.card W) := by
  have h1 := intervalColoringImpropriety_corona_le_max G H
  rw [(coronaFinOneIsoUnitCorona H).intervalColoringImpropriety_eq] at h1
  have h2 := intervalColoringImpropriety_unitCorona_le_natCard H
  rw [Nat.card_eq_fintype_card] at h2
  omega

private def modThreeCoronaColor {W : Type*} (idx : W → ℕ) : Option W → Option W → ℕ
  | none, some w => idx w % 3 + 1
  | some w, none => idx w % 3 + 1
  | some _, some _ => 2
  | none, none => 0

private lemma card_mod_three_fiber_le {m r : ℕ} :
    ({i : Fin m | i.val % 3 = r} : Set (Fin m)).ncard ≤ (m + 2) / 3 := by
  let S : Set (Fin m) := {i : Fin m | i.val % 3 = r}
  change S.ncard ≤ (m + 2) / 3
  by_cases hr : 3 ≤ r
  · have hemp : S = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro i hi
      change i.val % 3 = r at hi
      omega
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  let q : S → Fin ((m + 2) / 3) := fun x ↦ ⟨x.1.val / 3, by have := x.1.isLt; omega⟩
  have hq_inj : Function.Injective q := by
    intro x₁ x₂ hq
    have hdiv : x₁.1.val / 3 = x₂.1.val / 3 := congrArg Fin.val hq
    have hm1 : x₁.1.val % 3 = r := x₁.2
    have hm2 : x₂.1.val % 3 = r := x₂.2
    apply Subtype.ext
    apply Fin.ext
    omega
  have hcard := Fintype.card_le_of_injective q hq_inj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
  exact hcard

private lemma intervalColoringImpropriety_unitCorona_le_ceil_third {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hW3 : 3 ≤ Fintype.card W) :
    (unitCorona H).intervalColoringImpropriety ≤
      max ((Fintype.card W + 2) / 3) (H.maxDegree + 1) := by
  classical
  let m := Fintype.card W
  let e : W ≃ Fin m := Fintype.equivFin W
  let idx : W → ℕ := fun w ↦ (e w).val
  let k := max ((m + 2) / 3) (H.maxDegree + 1)
  let C : (unitCorona H).EdgeLabeling ℕ :=
    EdgeLabeling.mk (fun a b _ ↦ modThreeCoronaColor idx a b)
      (fun a b _ ↦ by cases a <;> cases b <;> rfl)
  refine intervalColoringImpropriety_le (C := C) ⟨fun x ↦ ?_, fun x c ↦ ?_⟩
  · cases x with
    | none =>
      have hset : C.incidentColorSet none = Set.Icc 1 3 := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
        constructor
        · rintro ⟨_ | w, hw, rfl⟩
          · exact False.elim hw
          · change 1 ≤ idx w % 3 + 1 ∧ idx w % 3 + 1 ≤ 3
            omega
        · intro hc
          let i₀ : Fin m := ⟨c - 1, by omega⟩
          refine ⟨some (e.symm i₀), trivial, ?_⟩
          change (e (e.symm i₀)).val % 3 + 1 = c
          rw [e.apply_symm_apply]
          dsimp [i₀]
          omega
      rw [hset]
      exact Set.ordConnected_Icc
    | some w =>
      by_cases hw_iso : H.IsIsolated w
      · have hset : C.incidentColorSet (some w) = {idx w % 3 + 1} := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨y, hy, heq⟩ ↦ ?_, fun hc ↦ ⟨none, trivial, hc.symm⟩⟩
          cases y with
          | none => exact heq.symm
          | some z => exact False.elim (hw_iso z hy)
        rw [hset]
        exact Set.ordConnected_singleton
      · obtain ⟨z₀, hwz₀⟩ : ∃ z₀, H.Adj w z₀ := by
          by_contra hall; push Not at hall; exact hw_iso hall
        let cw := idx w % 3 + 1
        have hset : C.incidentColorSet (some w) = Set.Icc (min cw 2) (max cw 2) := by
          ext c
          simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
          constructor
          · rintro ⟨_ | _, _, rfl⟩
            · exact ⟨min_le_left cw 2, le_max_left cw 2⟩
            · exact ⟨min_le_right cw 2, le_max_right cw 2⟩
          · intro hc
            have hcw : cw = 1 ∨ cw = 2 ∨ cw = 3 := by dsimp [cw]; omega
            rcases hcw with h1 | h2 | h3
            · rw [h1] at hc
              rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
              · exact ⟨none, trivial, h1⟩
              · exact ⟨some z₀, hwz₀, rfl⟩
            · rw [h2] at hc
              have hc2 : c = 2 := by omega
              subst hc2
              exact ⟨some z₀, hwz₀, rfl⟩
            · rw [h3] at hc
              rcases (by omega : c = 2 ∨ c = 3) with rfl | rfl
              · exact ⟨some z₀, hwz₀, rfl⟩
              · exact ⟨none, trivial, h3⟩
        rw [hset]
        exact Set.ordConnected_Icc
  · refine ⟨C.finite_incidentColorNeighbors_of_finite x c, ?_⟩
    cases x with
    | none =>
      by_cases hc0 : c = 0
      · subst hc0
        have hemp_nb : C.incidentColorNeighbors none 0 = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro (_ | w) hz
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact hadj
          · obtain ⟨_, hcw⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change idx w % 3 + 1 = 0 at hcw
            omega
        rw [hemp_nb, Set.ncard_empty]
        exact Nat.zero_le k
      · let f : Fin m → Option W := fun i ↦ some (e.symm i)
        have hf_inj : Function.Injective f :=
          (Option.some_injective W).comp e.symm.injective
        have hsub : C.incidentColorNeighbors none c ⊆
            f '' {i : Fin m | i.val % 3 = c - 1} := by
          rintro (_ | w) hz
          · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            exact False.elim hadj
          · obtain ⟨_, hcw⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
            change (e w).val % 3 + 1 = c at hcw
            exact ⟨e w, by change (e w).val % 3 = c - 1; omega, by simp [f]⟩
        calc
          (C.incidentColorNeighbors none c).ncard
              ≤ (f '' {i : Fin m | i.val % 3 = c - 1}).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = ({i : Fin m | i.val % 3 = c - 1} : Set (Fin m)).ncard :=
                Set.ncard_image_of_injective _ hf_inj
          _ ≤ (m + 2) / 3 := card_mod_three_fiber_le
          _ ≤ k := le_max_left _ _
    | some w =>
      have hsub : C.incidentColorNeighbors (some w) c ⊆
          insert none (Option.some '' H.neighborSet w) := by
        rintro (_ | z) hz
        · exact Set.mem_insert _ _
        · obtain ⟨hadj, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
          exact Set.mem_insert_of_mem _ ⟨z, hadj, rfl⟩
      have hdeg_eq : (H.neighborSet w).ncard = H.degree w :=
        (congrArg Set.ncard (H.coe_neighborFinset w)).symm.trans
          ((Set.ncard_coe_finset _).trans (H.card_neighborFinset_eq_degree w))
      calc
        (C.incidentColorNeighbors (some w) c).ncard
            ≤ (insert none (Option.some '' H.neighborSet w)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (Option.some '' H.neighborSet w).ncard + 1 := Set.ncard_insert_le _ _
        _ = (H.neighborSet w).ncard + 1 := by
              rw [Set.ncard_image_of_injective _ (Option.some_injective W)]
        _ = H.degree w + 1 := by rw [hdeg_eq]
        _ ≤ H.maxDegree + 1 := Nat.add_le_add_right (H.degree_le_maxDegree w) 1
        _ ≤ k := le_max_right _ _

/-- **Improved Corona Upper Bound for `|V(H)| ≥ 3`**: for any finite simple graphs `G` and `H`
with `3 ≤ Fintype.card W`,
`(G.corona H).intervalColoringImpropriety ≤`
`max G.intervalColoringImpropriety (max ((Fintype.card W + 2) / 3) (H.maxDegree + 1))`. -/
theorem intervalColoringImpropriety_corona_le_max_ceil_third
    {V W : Type*} [Finite V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (hW3 : 3 ≤ Fintype.card W) :
    (G.corona H).intervalColoringImpropriety ≤
      max G.intervalColoringImpropriety
        (max ((Fintype.card W + 2) / 3) (H.maxDegree + 1)) := by
  have h1 := intervalColoringImpropriety_corona_le_max G H
  rw [(coronaFinOneIsoUnitCorona H).intervalColoringImpropriety_eq] at h1
  have h2 := intervalColoringImpropriety_unitCorona_le_ceil_third H hW3
  omega

end GeneralCoronaBounds

/-! ### Attainment example on `C_3 ⊙ P_2` -/

section AttainmentExample

/-- The corona product `(cycleGraph 3).corona (pathGraph 2)` is not interval colorable. -/
theorem not_isIntervalColorable_cycleThree_corona_pathTwo :
    ¬ ((cycleGraph 3).corona (pathGraph 2)).IsIntervalColorable := by
  rintro ⟨t, _, C, hC⟩
  have hprop := hC.isProperEdgeColoring
  have hC1 : ((cycleGraph 3).corona (pathGraph 2)).IsImproperIntervalColoring 1 C :=
    hC.isImproperIntervalColoring_one
  have hinj := isProperEdgeColoring_iff_forall_adj.mp hprop
  let G := (cycleGraph 3).corona (pathGraph 2)
  have hadj_ab : ∀ i : Fin 3, G.Adj (.inr (i, 0)) (.inr (i, 1)) := fun _ ↦
    ⟨rfl, show (pathGraph 2).Adj 0 1 by decide⟩
  have hadj_ia : ∀ i : Fin 3, G.Adj (.inl i) (.inr (i, 0)) := fun _ ↦ rfl
  have hadj_ib : ∀ i : Fin 3, G.Adj (.inl i) (.inr (i, 1)) := fun _ ↦ rfl
  have hstep_two : ∀ (i j k : Fin 3) (hij : G.Adj (.inl i) (.inl j))
      (hik : G.Adj (.inl i) (.inl k)), j ≠ k →
      Int.natAbs ((C.get (.inl i) (.inl j) hij : ℤ) -
        (C.get (.inl i) (.inl k) hik : ℤ)) = 2 := by
    intro i j k hij hik hjk
    let x : ℤ := (C.get (.inr (i, 0)) (.inr (i, 1)) (hadj_ab i) : ℤ)
    let ca : ℤ := (C.get (.inl i) (.inr (i, 0)) (hadj_ia i) : ℤ)
    let cb : ℤ := (C.get (.inl i) (.inr (i, 1)) (hadj_ib i) : ℤ)
    let cj : ℤ := (C.get (.inl i) (.inl j) hij : ℤ)
    let ck : ℤ := (C.get (.inl i) (.inl k) hik : ℤ)
    have hca_diff : ca = x - 1 ∨ ca = x + 1 := by
      have ha_iso : ¬ G.IsIsolated (.inr (i, 0)) := fun h ↦ h (.inl i) rfl
      have hicc := incidentColorSet_eq_Icc_of_finite hC1 ha_iso
      have hdeg : G.degree (.inr (i, 0)) = 2 := by fin_cases i <;> decide
      have hnc : (C.incidentColorSet (.inr (i, 0))).ncard = 2 := by
        rw [hprop.ncard_incidentColorSet_eq_degree, hdeg]
      have hlen : C.maxIncidentColor (.inr (i, 0)) = C.minIncidentColor (.inr (i, 0)) + 1 := by
        rw [hicc, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hnc
        have hle := C.minIncidentColor_le_maxIncidentColor (C.finite_incidentColorSet (.inr (i, 0)))
        omega
      obtain ⟨hm1_lo, hm1_hi⟩ :=
        Set.mem_Icc.mp (hicc ▸ C.mem_incidentColorSet_of_adj (hadj_ia i).symm)
      obtain ⟨hm2_lo, hm2_hi⟩ :=
        Set.mem_Icc.mp (hicc ▸ C.mem_incidentColorSet_of_adj (hadj_ab i))
      have hne_col : C.get (.inr (i, 0)) (.inl i) (hadj_ia i).symm ≠
          C.get (.inr (i, 0)) (.inr (i, 1)) (hadj_ab i) := fun heq ↦ by
        have := hinj (.inr (i, 0)) (.inl i) (.inr (i, 1)) (hadj_ia i).symm (hadj_ab i)
          (by simpa [EdgeLabeling.get_eq] using heq)
        cases this
      have hcomm : C.get (.inr (i, 0)) (.inl i) (hadj_ia i).symm =
          C.get (.inl i) (.inr (i, 0)) (hadj_ia i) := by rw [C.get_comm]
      dsimp only [ca, x]
      omega
    have hcb_diff : cb = x - 1 ∨ cb = x + 1 := by
      have hb_iso : ¬ G.IsIsolated (.inr (i, 1)) := fun h ↦ h (.inl i) rfl
      have hicc := incidentColorSet_eq_Icc_of_finite hC1 hb_iso
      have hdeg : G.degree (.inr (i, 1)) = 2 := by fin_cases i <;> decide
      have hnc : (C.incidentColorSet (.inr (i, 1))).ncard = 2 := by
        rw [hprop.ncard_incidentColorSet_eq_degree, hdeg]
      have hlen : C.maxIncidentColor (.inr (i, 1)) = C.minIncidentColor (.inr (i, 1)) + 1 := by
        rw [hicc, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hnc
        have hle := C.minIncidentColor_le_maxIncidentColor (C.finite_incidentColorSet (.inr (i, 1)))
        omega
      obtain ⟨hm1_lo, hm1_hi⟩ :=
        Set.mem_Icc.mp (hicc ▸ C.mem_incidentColorSet_of_adj (hadj_ib i).symm)
      obtain ⟨hm2_lo, hm2_hi⟩ :=
        Set.mem_Icc.mp (hicc ▸ C.mem_incidentColorSet_of_adj (hadj_ab i).symm)
      have hne_col : C.get (.inr (i, 1)) (.inl i) (hadj_ib i).symm ≠
          C.get (.inr (i, 1)) (.inr (i, 0)) (hadj_ab i).symm := fun heq ↦ by
        have := hinj (.inr (i, 1)) (.inl i) (.inr (i, 0)) (hadj_ib i).symm (hadj_ab i).symm
          (by simpa [EdgeLabeling.get_eq] using heq)
        cases this
      have hcomm1 : C.get (.inr (i, 1)) (.inl i) (hadj_ib i).symm =
          C.get (.inl i) (.inr (i, 1)) (hadj_ib i) := by rw [C.get_comm]
      have hcomm2 : C.get (.inr (i, 1)) (.inr (i, 0)) (hadj_ab i).symm =
          C.get (.inr (i, 0)) (.inr (i, 1)) (hadj_ab i) := by rw [C.get_comm]
      dsimp only [cb, x]
      omega
    have hcab_ne : ca ≠ cb := fun heq ↦ by
      have hnat : C.get (.inl i) (.inr (i, 0)) (hadj_ia i) =
          C.get (.inl i) (.inr (i, 1)) (hadj_ib i) := Int.ofNat.inj heq
      have := hinj (.inl i) (.inr (i, 0)) (.inr (i, 1)) (hadj_ia i) (hadj_ib i)
        (by simpa [EdgeLabeling.get_eq] using hnat)
      simp at this
    have hi_iso : ¬ G.IsIsolated (.inl i) := fun h ↦ h (.inr (i, 0)) rfl
    have hicc := incidentColorSet_eq_Icc_of_finite hC1 hi_iso
    have hdeg_i : G.degree (.inl i) = 4 := by fin_cases i <;> decide
    have hnc_i : (C.incidentColorSet (.inl i)).ncard = 4 := by
      rw [hprop.ncard_incidentColorSet_eq_degree, hdeg_i]
    have hlen_i : C.maxIncidentColor (.inl i) = C.minIncidentColor (.inl i) + 3 := by
      rw [hicc, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hnc_i
      have hle := C.minIncidentColor_le_maxIncidentColor (C.finite_incidentColorSet (.inl i))
      omega
    obtain ⟨hma_lo, hma_hi⟩ :=
      Set.mem_Icc.mp (hicc ▸ C.mem_incidentColorSet_of_adj (hadj_ia i))
    obtain ⟨hmb_lo, hmb_hi⟩ :=
      Set.mem_Icc.mp (hicc ▸ C.mem_incidentColorSet_of_adj (hadj_ib i))
    obtain ⟨hmj_lo, hmj_hi⟩ :=
      Set.mem_Icc.mp (hicc ▸ C.mem_incidentColorSet_of_adj hij)
    obtain ⟨hmk_lo, hmk_hi⟩ :=
      Set.mem_Icc.mp (hicc ▸ C.mem_incidentColorSet_of_adj hik)
    have hja_ne : cj ≠ ca := fun heq ↦ by
      have := hinj (.inl i) (.inl j) (.inr (i, 0)) hij (hadj_ia i)
        (by simpa [EdgeLabeling.get_eq] using Int.ofNat.inj heq)
      cases this
    have hjb_ne : cj ≠ cb := fun heq ↦ by
      have := hinj (.inl i) (.inl j) (.inr (i, 1)) hij (hadj_ib i)
        (by simpa [EdgeLabeling.get_eq] using Int.ofNat.inj heq)
      cases this
    have hka_ne : ck ≠ ca := fun heq ↦ by
      have := hinj (.inl i) (.inl k) (.inr (i, 0)) hik (hadj_ia i)
        (by simpa [EdgeLabeling.get_eq] using Int.ofNat.inj heq)
      cases this
    have hkb_ne : ck ≠ cb := fun heq ↦ by
      have := hinj (.inl i) (.inl k) (.inr (i, 1)) hik (hadj_ib i)
        (by simpa [EdgeLabeling.get_eq] using Int.ofNat.inj heq)
      cases this
    have hjk_col_ne : cj ≠ ck := fun heq ↦ hjk <| Sum.inl.inj <|
      hinj (.inl i) (.inl j) (.inl k) hij hik
        (by simpa [EdgeLabeling.get_eq] using Int.ofNat.inj heq)
    dsimp only [ca, cb, cj, ck] at hca_diff hcb_diff hcab_ne hja_ne hjb_ne hka_ne hkb_ne hjk_col_ne
    omega
  have h01 : G.Adj (.inl 0) (.inl 1) := by decide
  have h12 : G.Adj (.inl 1) (.inl 2) := by decide
  have h20 : G.Adj (.inl 2) (.inl 0) := by decide
  have s0 := hstep_two 0 1 2 h01 h20.symm (by decide)
  have s1 := hstep_two 1 0 2 h01.symm h12 (by decide)
  have s2 := hstep_two 2 1 0 h12.symm h20 (by decide)
  have hc01 : C.get (.inl 1) (.inl 0) h01.symm = C.get (.inl 0) (.inl 1) h01 := by
    rw [C.get_comm]
  have hc12 : C.get (.inl 2) (.inl 1) h12.symm = C.get (.inl 1) (.inl 2) h12 := by
    rw [C.get_comm]
  have hc20 : C.get (.inl 0) (.inl 2) h20.symm = C.get (.inl 2) (.inl 0) h20 := by
    rw [C.get_comm]
  rw [hc20] at s0
  rw [hc01] at s1
  rw [hc12] at s2
  omega

/-- The corona product `(cycleGraph 3).corona (pathGraph 2)` has interval coloring impropriety `2`.
-/
theorem intervalColoringImpropriety_cycleThree_corona_pathTwo :
    ((cycleGraph 3).corona (pathGraph 2)).intervalColoringImpropriety = 2 := by
  have hle : ((cycleGraph 3).corona (pathGraph 2)).intervalColoringImpropriety ≤ 2 := by
    have h1 := intervalColoringImpropriety_corona_le_max_card (cycleGraph 3) (pathGraph 2)
    have h2 : (cycleGraph 3).intervalColoringImpropriety = 2 :=
      intervalColoringImpropriety_cycleGraph_of_odd (by decide) ⟨1, rfl⟩
    rw [Fintype.card_fin] at h1
    omega
  have hne_bot : (cycleGraph 3).corona (pathGraph 2) ≠ ⊥ := fun hbot ↦ by
    have hadj : ((cycleGraph 3).corona (pathGraph 2)).Adj (.inl 0) (.inr (0, 0)) := rfl
    rw [hbot] at hadj
    exact hadj
  have hge1 := one_le_intervalColoringImpropriety_iff.mpr hne_bot
  have hne1 : ((cycleGraph 3).corona (pathGraph 2)).intervalColoringImpropriety ≠ 1 := fun h1 ↦
    not_isIntervalColorable_cycleThree_corona_pathTwo (intervalColoringImpropriety_eq_one_iff.mp h1)
  omega

end AttainmentExample

/-! ### Open problem statements from Sections 6 and 7 -/

section OpenQuestions

/-- Open question on general corona products: whether for all finite simple graphs `G` and `H`,
`(G.corona H).intervalColoringImpropriety ≤`
`max G.intervalColoringImpropriety (H.intervalColoringImpropriety + 1)`. -/
def CoronaImproprietyQuestion.{u, v} : Prop :=
  ∀ {V : Type u} {W : Type v} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
    (G.corona H).intervalColoringImpropriety ≤
      max G.intervalColoringImpropriety (H.intervalColoringImpropriety + 1)

/-- Open question on `k`-trees: whether for every `k : ℕ`, there exists a bound `B : ℕ` depending
only on `k` such that every finite `k`-tree `G` satisfies `G.intervalColoringImpropriety ≤ B`. -/
def KTreeBoundedImproprietyQuestion.{u} : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    G.IsKTree k → G.intervalColoringImpropriety ≤ B

/-- A finite simple graph `G` is `2`-degenerate if every nonempty vertex subset `S` contains a
vertex `v ∈ S` with at most `2` neighbors inside `S`. -/
def IsTwoDegenerate {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ v : S, ((G.induce S).neighborSet v).ncard ≤ 2

/-- Open two-part question on `2`-degenerate graphs: whether every finite `2`-degenerate graph `G`
with `4 ≤ G.maxDegree` satisfies `G.intervalColoringImpropriety ≤ (G.maxDegree + 2) / 3`, and
whether there exists a universal constant `C : ℕ` bounding `G.intervalColoringImpropriety` over all
finite `2`-degenerate graphs `G`. -/
def TwoDegenerateImproprietyQuestion.{u} : Prop :=
  (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsTwoDegenerate G → 4 ≤ G.maxDegree →
        G.intervalColoringImpropriety ≤ (G.maxDegree + 2) / 3) ∧
    (∃ C : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      IsTwoDegenerate G → G.intervalColoringImpropriety ≤ C)

end OpenQuestions

end Papers.arxiv_2312_14881
