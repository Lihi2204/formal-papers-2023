module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity
public import Papers.arxiv_2308_10600.VertexCoverPerturb

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.BipartiteCrossing
import Papers.arxiv_2308_10600.ForbiddenClique
import Papers.arxiv_2308_10600.ForestPathPartition
import Papers.arxiv_2308_10600.NeighborhoodDiversity

/-!
# Vertex-Cover and Neighborhood-Diversity Kernels (Theorem 3, Theorem 4)

Formalizes the structural kernels of Sections 5 and 6 (`main.tex:719-818`) of arXiv:2308.10600:

* **Theorem 3 (`theorem:vertex_cover`, `main.tex:719`, `exists_vc_kernel_of_vc`,
  `exists_vc_kernel`)**: Given a vertex cover `C` of size `k` (or parameterized by `vcn G`),
  `(G, b, β)` admits an equivalent kernel `(G', b', β')` with `b' ≤ b`, at most
  `60 * (b + 1) * 2 ^ k` vertices, and at most `max 15 (k * N)` edges.
* **Theorem 4 (`main.tex:812`, `exists_nd_kernel`)**: Parameterized by neighborhood diversity
  `d = G.neighborhoodDiversity` and `b`, `(G, b, β)` admits an equivalent kernel `(G', b', β')`
  with `b' ≤ b`, at most `25 * (d + 1) ^ 2 + 10 * b * (d + 1)` vertices, and total size
  `N + |E(G')| ≤ 2000 * (b + 1) ^ 2 * (d + 1) * 2 ^ d` (in fact polynomial in `b + d`).

## Main results

* `exists_vc_kernel_of_vc`, `exists_vc_kernel`: Theorem 3 (`theorem:vertex_cover`).
* `exists_nd_kernel`: Theorem 4 (neighborhood diversity kernel).
-/

public section

namespace Papers.arxiv_2308_10600

open scoped BigOperators

/-! ### 2. Unified Type-Trimming Reduction on a 2-Core -/

/-- Graph isomorphism inserting a degree-`2` vertex `w' ∉ S` with neighborhood `{u, v} ⊆ S`
into `G.induce S`. -/
private noncomputable def isoAddType2Induce {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {u v w' : V} (hu : u ∈ S) (hv : v ∈ S) (hw' : w' ∉ S)
    (hnbr : ∀ x : V, G.Adj w' x ↔ x = u ∨ x = v) :
    addType2Vertex (G.induce (S : Set V)) ⟨u, hu⟩ ⟨v, hv⟩ ≃g
      G.induce ((insert w' S : Finset V) : Set V) where
  toFun := Option.elim' ⟨w', Finset.mem_insert_self _ _⟩
    fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  invFun := fun x =>
    if h : x.1 = w' then none
    else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
  left_inv := fun a => by
    cases a with
    | none => simp
    | some x =>
      have hne : x.1 ≠ w' := fun h => hw' (h ▸ x.2)
      simp [hne]
  right_inv := fun x => by
    by_cases h : x.1 = w'
    · simp only [h, ↓reduceDIte, Option.elim']; exact Subtype.ext h.symm
    · simp [h]
  map_rel_iff' := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none =>
        simp only [Option.elim', Equiv.coe_fn_mk, SimpleGraph.irrefl]
      | some y =>
        rw [addType2Vertex_adj_none_some]
        change G.Adj w' y.1 ↔ y = ⟨u, hu⟩ ∨ y = ⟨v, hv⟩
        simp only [Subtype.ext_iff]
        exact hnbr y.1
    | some x =>
      cases b with
      | none =>
        rw [addType2Vertex_adj_some_none]
        change G.Adj x.1 w' ↔ x = ⟨u, hu⟩ ∨ x = ⟨v, hv⟩
        simp only [Subtype.ext_iff]
        rw [G.adj_comm]; exact hnbr x.1
      | some y =>
        rw [addType2Vertex_adj_some_some]
        rfl

/-- Universal constant-size no-instance: `K_6` admits no `0`-bend RAC drawing. -/
private theorem not_hasBRACDrawing_K6 :
    ¬ HasBRACDrawing (SimpleGraph.completeGraph (Fin 6)) 0 (fun _ => 0) := fun h =>
  not_hasStraightLineRACDrawing_completeGraph_six
    ((hasStraightLineRACDrawing_iff_hasBRACDrawing_zero _ _).mpr h)

/-- Unified 2-core type-trimming kernel engine: given a 2-core graph `G2` (`∀ v, 2 ≤ G2.degree v`)
with a vertex cover `C2`, either some type `S ⊆ C2` of size `≥ 3` exceeds `max 2 (7 - S.card) + b`
(in which case `¬ HasBRACDrawing G2 b β2`), or there is an induced vertex subset `V_keep ⊇ C2`
such that `HasBRACDrawing (G2.induce V_keep) b _ ↔ HasBRACDrawing G2 b β2` and every type `S`
present in `V2 \ C2` has at most `4 + b` kept members (if `S.card ≥ 3`) or at most
`4 * C2.card + 10 + 5 * b` kept members (if `S.card = 2`). -/
private theorem vc_twoCore_trim {V2 : Type*} [Fintype V2] [DecidableEq V2]
    (G2 : SimpleGraph V2) [DecidableRel G2.Adj]
    (hdeg : ∀ v : V2, 2 ≤ G2.degree v)
    (C2 : Finset V2) (hC2 : G2.IsVertexCover (C2 : Set V2))
    (b : ℕ) (β2 : Sym2 V2 → Fin 4) :
    (¬ HasBRACDrawing G2 b β2) ∨
    ∃ V_keep : Finset V2,
      C2 ⊆ V_keep ∧
      (HasBRACDrawing (G2.induce (V_keep : Set V2)) b (fun e => β2 (Sym2.map Subtype.val e)) ↔
        HasBRACDrawing G2 b β2) ∧
      (∀ S : Finset V2, 3 ≤ S.card → (V_keep ∩ vcTypeClass G2 C2 S).card ≤ 4 + b) ∧
      (∀ S : Finset V2, S.card = 2 →
        (V_keep ∩ vcTypeClass G2 C2 S).card ≤ 4 * C2.card + 10 + 5 * b) ∧
      (∀ w ∈ V_keep \ C2, 2 ≤ (vcType G2 C2 w).card) := by
  classical
  -- Every vertex `w ∉ C2` has `2 ≤ (vcType G2 C2 w).card`.
  have htype_ge2 : ∀ w : V2, w ∉ C2 → 2 ≤ (vcType G2 C2 w).card := by
    intro w hwC
    have hsub : G2.neighborFinset w ⊆ vcType G2 C2 w := fun x hx => by
      have hadj := (SimpleGraph.mem_neighborFinset G2 w x).mp hx
      exact (mem_vcType_iff G2 C2 w x).mpr ⟨(hC2 hadj).resolve_left hwC, hadj⟩
    have := hdeg w
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
    exact this.trans (Finset.card_le_card hsub)
  by_cases hover : ∃ S ∈ C2.powerset, 3 ≤ S.card ∧
      max 2 (7 - S.card) + b < (vcTypeClass G2 C2 S).card
  · left
    obtain ⟨S, hS_pow, hS3, hgt⟩ := hover
    intro hdraw
    have hle := card_vcTypeClass_le_of_three_le (Finset.mem_powerset.mp hS_pow) hS3 hdraw
    omega
  · right
    push Not at hover
    let M : ℕ := 4 * C2.card + 10 + 5 * b
    -- For each `S ∈ C2.powerset` with `S.card = 2`, choose a kept subset of size `min |T_S| M`.
    have hex_trim : ∀ S : Finset V2, ∃ K : Finset V2,
        K ⊆ vcTypeClass G2 C2 S ∧ K.card = min (vcTypeClass G2 C2 S).card M := fun S =>
      Finset.exists_subset_card_eq (Nat.min_le_left _ _)
    let keepOf : Finset V2 → Finset V2 := fun S =>
      if S.card = 2 then Classical.choose (hex_trim S) else vcTypeClass G2 C2 S
    let V_keep : Finset V2 := C2 ∪ C2.powerset.biUnion keepOf
    have hC2_sub : C2 ⊆ V_keep := Finset.subset_union_left
    have hkeep_sub : ∀ S, keepOf S ⊆ vcTypeClass G2 C2 S := fun S => by
      dsimp only [keepOf]; split_ifs
      · exact (Classical.choose_spec (hex_trim S)).1
      · exact Finset.Subset.rfl
    have hdisj_types : ∀ S₁ S₂ : Finset V2, S₁ ≠ S₂ →
        Disjoint (vcTypeClass G2 C2 S₁) (vcTypeClass G2 C2 S₂) := fun S₁ S₂ hne =>
      Finset.disjoint_left.mpr fun v h1 h2 =>
        hne (((mem_vcTypeClass_iff G2 C2 S₁ v).mp h1).2.symm.trans
          ((mem_vcTypeClass_iff G2 C2 S₂ v).mp h2).2)
    have hinter_eq : ∀ S : Finset V2, S ⊆ C2 → V_keep ∩ vcTypeClass G2 C2 S = keepOf S := by
      intro S hS
      ext v
      simp only [Finset.mem_inter, V_keep, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_powerset]
      constructor
      · rintro ⟨hvC | ⟨S', _, hvK⟩, hvT⟩
        · exact (((mem_vcTypeClass_iff G2 C2 S v).mp hvT).1 hvC).elim
        · have hvT' := hkeep_sub S' hvK
          have hEq : S' = S :=
            ((mem_vcTypeClass_iff G2 C2 S' v).mp hvT').2.symm.trans
              ((mem_vcTypeClass_iff G2 C2 S v).mp hvT).2
          rwa [hEq] at hvK
      · intro hvK
        exact ⟨Or.inr ⟨S, hS, hvK⟩, hkeep_sub S hvK⟩
    have hcard_ge3 : ∀ S : Finset V2, 3 ≤ S.card → (V_keep ∩ vcTypeClass G2 C2 S).card ≤ 4 + b := by
      intro S hS3
      by_cases hSC : S ⊆ C2
      · rw [hinter_eq S hSC]
        have hne2 : S.card ≠ 2 := by omega
        simp only [keepOf, hne2, ↓reduceIte]
        have hle := hover S (Finset.mem_powerset.mpr hSC) hS3
        omega
      · have hemp : vcTypeClass G2 C2 S = ∅ := by
          ext v; simp only [mem_vcTypeClass_iff, Finset.notMem_empty, iff_false, not_and]
          intro _ heq; exact hSC (heq ▸ vcType_subset G2 C2 v)
        simp [hemp]
    have hcard_eq2 : ∀ S : Finset V2, S.card = 2 → (V_keep ∩ vcTypeClass G2 C2 S).card ≤ M := by
      intro S hS2
      by_cases hSC : S ⊆ C2
      · rw [hinter_eq S hSC]
        simp only [keepOf, hS2, ↓reduceIte]
        rw [(Classical.choose_spec (hex_trim S)).2]; exact Nat.min_le_right _ _
      · have hemp : vcTypeClass G2 C2 S = ∅ := by
          ext v; simp only [mem_vcTypeClass_iff, Finset.notMem_empty, iff_false, not_and]
          intro _ heq; exact hSC (heq ▸ vcType_subset G2 C2 v)
        simp [hemp]
    -- Every vertex outside `V_keep` has a degree-`2` type `S ⊆ C2` whose `V_keep`-slice
    -- has size `M`.
    have hout_type2 : ∀ w : V2, w ∉ V_keep →
        (vcType G2 C2 w).card = 2 ∧
        (V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 w)).card = M := by
      intro w hw
      have hwC : w ∉ C2 := fun hc => hw (hC2_sub hc)
      set S := vcType G2 C2 w
      have hSC : S ⊆ C2 := vcType_subset G2 C2 w
      have hwT : w ∈ vcTypeClass G2 C2 S := (mem_vcTypeClass_iff G2 C2 S w).mpr ⟨hwC, rfl⟩
      have hS2 : S.card = 2 := by
        by_contra hne2
        have hge2 := htype_ge2 w hwC
        have hkeep_eq : keepOf S = vcTypeClass G2 C2 S := by simp [keepOf, hne2]
        exact hw (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨S, Finset.mem_powerset.mpr hSC, hkeep_eq ▸ hwT⟩))
      refine ⟨hS2, ?_⟩
      rw [hinter_eq S hSC]
      simp only [keepOf, hS2, ↓reduceIte]
      rw [(Classical.choose_spec (hex_trim S)).2]
      by_contra hneM
      have hlt : (vcTypeClass G2 C2 S).card < M := by omega
      have hcard_eq : (Classical.choose (hex_trim S)).card = (vcTypeClass G2 C2 S).card := by
        rw [(Classical.choose_spec (hex_trim S)).2]; omega
      have heq_set := Finset.eq_of_subset_of_card_le (Classical.choose_spec (hex_trim S)).1
        hcard_eq.ge
      exact hw (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨S, Finset.mem_powerset.mpr hSC, by simp [keepOf, hS2, heq_set, hwT]⟩))
    -- Backward equivalence by induction on `(Finset.univ \ A).card` for `V_keep ⊆ A`.
    have hback : ∀ n : ℕ, ∀ A : Finset V2, V_keep ⊆ A → (Finset.univ \ A).card = n →
        HasBRACDrawing (G2.induce (A : Set V2)) b (fun e => β2 (Sym2.map Subtype.val e)) →
        HasBRACDrawing G2 b β2 := by
      intro n
      induction n with
      | zero =>
        intro A _ hzero hdraw
        have hA_univ : A = Finset.univ := by
          have hemp := Finset.card_eq_zero.mp hzero
          ext x; simp only [Finset.mem_univ, iff_true]
          by_contra hx
          exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
        let e : G2.induce (A : Set V2) ≃g G2 :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, hA_univ ▸ Finset.mem_univ x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have hβ_eq : (fun e' => β2 (Sym2.map Subtype.val e')) =
            (fun e' => β2 (Sym2.map e e')) := rfl
        rw [hβ_eq] at hdraw
        exact (hasBRACDrawing_iso_iff e).mp hdraw
      | succ n ih =>
        intro A hsub hcard hdraw
        have hne : (Finset.univ \ A).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w', hw'_mem⟩ := hne
        have hw'A : w' ∉ A := (Finset.mem_sdiff.mp hw'_mem).2
        have hw'K : w' ∉ V_keep := fun h => hw'A (hsub h)
        obtain ⟨hS2, hMcard⟩ := hout_type2 w' hw'K
        obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp hS2
        have huC : u ∈ C2 := vcType_subset G2 C2 w' (hSuv.symm ▸ Finset.mem_insert_self u {v})
        have hvC : v ∈ C2 := vcType_subset G2 C2 w'
          (hSuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have huA : u ∈ A := hsub (hC2_sub huC)
        have hvA : v ∈ A := hsub (hC2_sub hvC)
        -- Lift `C2` into `A` and apply Repaired Lemma 6 + Lemma 7!
        let GA := G2.induce (A : Set V2)
        let βA : Sym2 (A : Set V2) → Fin 4 := fun e => β2 (Sym2.map Subtype.val e)
        let CA : Finset (A : Set V2) := Finset.univ.filter fun x => x.1 ∈ C2
        have hCA_vc : GA.IsVertexCover (CA : Set (A : Set V2)) := fun x y hxy => by
          rcases hC2 hxy with hx | hy
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        have hCA_card : CA.card = C2.card := by
          have : CA.image Subtype.val = C2 := by
            ext x; simp only [CA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Subtype.exists]
            exact ⟨fun ⟨_, _, hxC, h⟩ => h ▸ hxC, fun hxC => ⟨x, hsub (hC2_sub hxC), hxC, rfl⟩⟩
          rw [← this, Finset.card_image_of_injective _ Subtype.val_injective]
        let uA : (A : Set V2) := ⟨u, huA⟩
        let vA : (A : Set V2) := ⟨v, hvA⟩
        have huA_mem : uA ∈ CA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩
        have hvA_mem : vA ∈ CA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩
        have huvA : uA ≠ vA := fun h => huv (congrArg Subtype.val h)
        -- `vcTypeClass GA CA {uA, vA}` has size `≥ M = 4 * C2.card + 10 + 5 * b`.
        have htype_card : M ≤ (vcTypeClass GA CA {uA, vA}).card := by
          let img : Finset (A : Set V2) :=
            (V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 w')).attach.image
              fun x => ⟨x.1, hsub (Finset.mem_inter.mp x.2).1⟩
          have hsub_t : img ⊆ vcTypeClass GA CA {uA, vA} := by
            intro x hx
            obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx
            have hyT := (Finset.mem_inter.mp hy).2
            obtain ⟨hyC, hyType⟩ := (mem_vcTypeClass_iff G2 C2 _ y).mp hyT
            rw [mem_vcTypeClass_iff]
            refine ⟨fun h => hyC (Finset.mem_filter.mp h).2, ?_⟩
            ext c
            simp only [mem_vcType_iff, CA, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, uA, vA]
            have hmem_s : c.1 ∈ vcType G2 C2 y ↔ c.1 = u ∨ c.1 = v := by
              rw [hyType, hSuv]; simp
            rw [mem_vcType_iff] at hmem_s
            exact hmem_s
          have himg_card : img.card = M := by
            dsimp only [img]
            have hinj : Function.Injective (fun x : {y // y ∈ V_keep ∩ vcTypeClass G2 C2
                (vcType G2 C2 w')} => (⟨x.1, hsub (Finset.mem_inter.mp x.2).1⟩ : (A : Set V2))) :=
              fun _ _ h => Subtype.ext (congrArg (fun z : (A : Set V2) => z.1) h)
            rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hMcard]
          rw [← himg_card]; exact Finset.card_le_card hsub_t
        obtain ⟨DA, hDA⟩ := (hasBRACDrawing_iff GA b βA).mp hdraw
        let Bad := (vcTypeClass GA CA {uA, vA}).filter fun x =>
          MemberInvolvedInCrossing DA x ∨ ¬ MemberBendFree DA x
        have hBad_le : Bad.card ≤ 4 * CA.card + 9 + 5 * b := by
          convert card_type2_crossing_or_bent_le hCA_vc huA_mem hvA_mem huvA hDA
        have hGood_ne : (vcTypeClass GA CA {uA, vA} \ Bad).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
          dsimp only [Bad] at hBad_le ⊢
          omega
        obtain ⟨w₀, hw₀⟩ := hGood_ne
        obtain ⟨hw₀T, hw₀_notBad⟩ := Finset.mem_sdiff.mp hw₀
        have hw₀_clean : ¬ MemberInvolvedInCrossing DA w₀ ∧ MemberBendFree DA w₀ := by
          simp only [Bad, Finset.mem_filter, hw₀T, true_and, not_or, not_not] at hw₀_notBad
          exact hw₀_notBad
        -- Apply Lemma 7 to obtain a drawing of `addType2Vertex GA uA vA`, then transport across
        -- `isoAddType2Induce` to `G2.induce (insert w' A)`!
        have hw'_nbr : ∀ x : V2, G2.Adj w' x ↔ x = u ∨ x = v := fun x => by
          have hw'T : w' ∈ vcTypeClass G2 C2 {u, v} :=
            (mem_vcTypeClass_iff G2 C2 {u, v} w').mpr ⟨fun h => hw'A (hsub (hC2_sub h)), hSuv⟩
          simpa using adj_iff_mem_of_mem_vcTypeClass hC2 hw'T x
        let eIso := isoAddType2Induce G2 huA hvA hw'A hw'_nbr
        let βIns : Sym2 ((insert w' A : Finset V2) : Set V2) → Fin 4 :=
          fun e => β2 (Sym2.map Subtype.val e)
        have hdraw_add : HasBRACDrawing (addType2Vertex GA uA vA) b
            (fun e => βIns (Sym2.map eIso e)) :=
          hasBRACDrawing_addType2Vertex hCA_vc huA_mem hvA_mem huvA hDA hw₀T
            hw₀_clean.2 hw₀_clean.1 (fun x y => rfl)
        have hdraw_ins : HasBRACDrawing (G2.induce ((insert w' A : Finset V2) : Set V2)) b βIns :=
          (hasBRACDrawing_iso_iff eIso).mp hdraw_add
        have hcard_ins : (Finset.univ \ insert w' A).card = n := by
          have : Finset.univ \ insert w' A = (Finset.univ \ A).erase w' := by
            ext x; simp [not_or]
          rw [this, Finset.card_erase_of_mem hw'_mem, hcard]; omega
        exact ih (insert w' A) (hsub.trans (Finset.subset_insert w' A)) hcard_ins hdraw_ins
    refine ⟨V_keep, hC2_sub, ⟨hback _ V_keep Finset.Subset.rfl rfl,
      fun h => hasBRACDrawing_induce h⟩, hcard_ge3, hcard_eq2, fun w hw =>
      htype_ge2 w (Finset.mem_sdiff.mp hw).2⟩

/-! ### 3. Theorem 3 (`theorem:vertex_cover`) -/

/-- Arithmetic helper: `k + 2^k * (4 + b) + k^2 * (4 * k + 10 + 5 * b) ≤ 60 * (b + 1) * 2^k`. -/
private theorem vc_kernel_arith (k b : ℕ) :
    k + 2 ^ k * (4 + b) + k ^ 2 * (4 * k + 10 + 5 * b) ≤ 60 * (b + 1) * 2 ^ k := by
  have h2 : k ^ 2 ≤ 2 * 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | _ | _ | _ | n
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · have : (n + 4 + 1) ^ 2 ≤ 2 * (n + 4) ^ 2 := by
          calc (n + 4 + 1) ^ 2 = n ^ 2 + 10 * n + 25 := by ring
            _ ≤ 2 * n ^ 2 + 16 * n + 32 := by omega
            _ = 2 * (n + 4) ^ 2 := by ring
        calc (n + 4 + 1) ^ 2 ≤ 2 * (n + 4) ^ 2 := this
          _ ≤ 2 * (2 * 2 ^ (n + 4)) := Nat.mul_le_mul_left 2 ih
          _ = 2 * 2 ^ (n + 4 + 1) := by ring
  have h3 : k ^ 3 ≤ 5 * 2 ^ k := by
    clear h2
    induction k with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | _ | _ | _ | _ | _ | _ | n
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · have : (n + 7 + 1) ^ 3 ≤ 2 * (n + 7) ^ 3 := by
          calc (n + 7 + 1) ^ 3 = n ^ 3 + 24 * n ^ 2 + 192 * n + 512 := by ring
            _ ≤ 2 * n ^ 3 + 42 * n ^ 2 + 294 * n + 686 := by omega
            _ = 2 * (n + 7) ^ 3 := by ring
        calc (n + 7 + 1) ^ 3 ≤ 2 * (n + 7) ^ 3 := this
          _ ≤ 2 * (5 * 2 ^ (n + 7)) := Nat.mul_le_mul_left 2 ih
          _ = 5 * 2 ^ (n + 7 + 1) := by ring
  have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have h4 : k ^ 2 * (4 * k + 10 + 5 * b) = 4 * k ^ 3 + 10 * k ^ 2 + 5 * b * k ^ 2 := by ring
  rw [h4]
  have h5 : 5 * b * k ^ 2 ≤ 10 * b * 2 ^ k := by nlinarith
  have h6 : 2 ^ k * (4 + b) = 4 * 2 ^ k + b * 2 ^ k := by ring
  rw [h6]
  nlinarith

/-- Edge count of any graph with a vertex cover of size `≤ k` on `N` vertices is at most `k * N`. -/
private theorem card_edgeFinset_le_vc_mul_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hC : G.IsVertexCover (C : Set V)) :
    G.edgeFinset.card ≤ C.card * Fintype.card V := by
  classical
  let f : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hsub : G.edgeFinset ⊆ (C ×ˢ (Finset.univ : Finset V)).image f := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rcases hC hxy with hx | hy
      · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩,
          Sym2.eq_swap⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp [Finset.card_product]))

/-- **Theorem 3 (`theorem:vertex_cover`, `main.tex:719`, given vertex cover `C`)**:
Given an instance `(G, b, β)` and a vertex cover `C` of `G` of size `k = C.card`, there exists an
equivalent instance `(G', b', β')` on `Fin N` with `b' ≤ b`, `N ≤ 60 * (b + 1) * 2 ^ k`, and
`G'.edgeFinset.card ≤ max 15 (k * N)`. -/
theorem exists_vc_kernel_of_vc {V : Type*} [Finite V] (G : SimpleGraph V)
    (C : Finset V) (hC : G.IsVertexCover (C : Set V)) (b : ℕ) (β : Sym2 V → Fin 4) :
    ∃ (N : ℕ) (G' : SimpleGraph (Fin N)) (b' : ℕ) (β' : Sym2 (Fin N) → Fin 4),
      let _ : DecidableRel G'.Adj := Classical.decRel _
      b' ≤ b ∧
      N ≤ 60 * (b + 1) * 2 ^ C.card ∧
      G'.edgeFinset.card ≤ max 15 (C.card * N) ∧
      (HasBRACDrawing G' b' β' ↔ HasBRACDrawing G b β) := by
  classical
  let _ := Fintype.ofFinite V
  let V2 : Finset V := twoCoreVerts G
  let G2 : SimpleGraph (V2 : Set V) := G.induce (V2 : Set V)
  let β2 : Sym2 (V2 : Set V) → Fin 4 := fun e => β (Sym2.map Subtype.val e)
  have h2core_iff : HasBRACDrawing G2 b β2 ↔ HasBRACDrawing G b β :=
    hasBRACDrawing_twoCore_iff
  let C2 : Finset (V2 : Set V) := Finset.univ.filter fun x => x.1 ∈ C
  have hC2_vc : G2.IsVertexCover (C2 : Set (V2 : Set V)) := fun x y hxy => by
    rcases hC hxy with hx | hy
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  have hC2_le : C2.card ≤ C.card := by
    have hsub : C2.image Subtype.val ⊆ C := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hy).2
    rw [← Finset.card_image_of_injective C2 Subtype.val_injective]
    exact Finset.card_le_card hsub
  rcases vc_twoCore_trim G2 (two_le_degree_twoCore G) C2 hC2_vc b β2 with hno |
      ⟨V_keep, hC2_sub, hiff, hge3, heq2, hmin2⟩
  · -- Return trivial no-instance `K_6` (`N = 6`, `15` edges, `b' = 0`).
    refine ⟨6, SimpleGraph.completeGraph (Fin 6), 0, fun _ => 0, Nat.zero_le _, ?_, ?_, ?_⟩
    · have : 1 ≤ 2 ^ C.card := Nat.one_le_two_pow
      nlinarith
    · let _ : DecidableRel (SimpleGraph.completeGraph (Fin 6)).Adj := Classical.decRel _
      have h15 : (SimpleGraph.completeGraph (Fin 6)).edgeFinset.card = 15 := by
        convert (show (@SimpleGraph.edgeFinset _ (SimpleGraph.completeGraph (Fin 6))
          (@SimpleGraph.fintypeEdgeSet _ _ Sym2.instFintype
            (SimpleGraph.Top.adjDecidable (Fin 6)))).card = 15 by decide)
      exact (le_of_eq h15).trans (le_max_left _ _)
    · exact iff_of_false not_hasBRACDrawing_K6 (fun h => hno (h2core_iff.mpr h))
  · -- Pull back `G2.induce V_keep` to `Fin V_keep.card`.
    let eFin : Fin V_keep.card ≃ (V_keep : Set (V2 : Set V)) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let G' : SimpleGraph (Fin V_keep.card) :=
      SimpleGraph.comap eFin (G2.induce (V_keep : Set (V2 : Set V)))
    let β' : Sym2 (Fin V_keep.card) → Fin 4 :=
      fun e => β2 (Sym2.map (Subtype.val ∘ eFin) e)
    let isoG : G' ≃g G2.induce (V_keep : Set (V2 : Set V)) :=
      { toEquiv := eFin
        map_rel_iff' := Iff.rfl }
    have hdraw_iff : HasBRACDrawing G' b β' ↔ HasBRACDrawing G b β := by
      have hβ_eq : β' = fun e => (fun e' => β2 (Sym2.map Subtype.val e')) (Sym2.map isoG e) := by
        funext e
        simp only [β', isoG, Sym2.map_map]
        rfl
      rw [hβ_eq]
      exact (hasBRACDrawing_iso_iff isoG).trans (hiff.trans h2core_iff)
    -- Bound `V_keep.card` by decomposing `V_keep = C2 ∪ ⋃_{S ∈ P(C2), |S|=2} (V_keep ∩ T_S) ∪ ...`
    have hV_sub : V_keep ⊆ C2 ∪
        ((C2.powerset.filter fun S => 3 ≤ S.card).biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S) ∪
        ((C2.powerset.filter fun S => S.card = 2).biUnion
          fun S => V_keep ∩ vcTypeClass G2 C2 S) := by
      intro x hx
      by_cases hxC : x ∈ C2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxC)
      · have hx2 := hmin2 x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)
        set S := vcType G2 C2 x
        have hSC : S ⊆ C2 := vcType_subset G2 C2 x
        have hxT : x ∈ vcTypeClass G2 C2 S := (mem_vcTypeClass_iff G2 C2 S x).mpr ⟨hxC, rfl⟩
        rcases eq_or_lt_of_le hx2 with h2 | hgt2
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSC, h2.symm⟩,
              Finset.mem_inter.mpr ⟨hx, hxT⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSC, hgt2⟩,
              Finset.mem_inter.mpr ⟨hx, hxT⟩⟩))
    have hcard_ge3_sum :
        ((C2.powerset.filter fun S => 3 ≤ S.card).biUnion
          fun S => V_keep ∩ vcTypeClass G2 C2 S).card ≤ 2 ^ C2.card * (4 + b) := by
      calc _ ≤ ∑ S ∈ C2.powerset.filter (fun S => 3 ≤ S.card),
              (V_keep ∩ vcTypeClass G2 C2 S).card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ C2.powerset.filter (fun S => 3 ≤ S.card), (4 + b) :=
            Finset.sum_le_sum fun S hS => hge3 S (Finset.mem_filter.mp hS).2
        _ = (C2.powerset.filter fun S => 3 ≤ S.card).card * (4 + b) := by simp
        _ ≤ C2.powerset.card * (4 + b) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
        _ = 2 ^ C2.card * (4 + b) := by rw [Finset.card_powerset]
    have hcard_eq2_types : (C2.powerset.filter fun S => S.card = 2).card ≤ C2.card ^ 2 := by
      have hsub2 : (C2.powerset.filter fun S => S.card = 2) ⊆
          (C2 ×ˢ C2).image fun p => ({p.1, p.2} : Finset (V2 : Set V)) := by
        intro S hS
        obtain ⟨hSpow, hS2⟩ := Finset.mem_filter.mp hS
        obtain ⟨a, c, _, rfl⟩ := Finset.card_eq_two.mp hS2
        have ha : a ∈ C2 := Finset.mem_powerset.mp hSpow (Finset.mem_insert_self a {c})
        have hc : c ∈ C2 := Finset.mem_powerset.mp hSpow
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
        exact Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, rfl⟩
      exact (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans
        (by simp [Finset.card_product, sq]))
    have hcard_eq2_sum :
        ((C2.powerset.filter fun S => S.card = 2).biUnion
          fun S => V_keep ∩ vcTypeClass G2 C2 S).card ≤
        C2.card ^ 2 * (4 * C2.card + 10 + 5 * b) := by
      calc _ ≤ ∑ S ∈ C2.powerset.filter (fun S => S.card = 2),
              (V_keep ∩ vcTypeClass G2 C2 S).card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ C2.powerset.filter (fun S => S.card = 2),
              (4 * C2.card + 10 + 5 * b) :=
            Finset.sum_le_sum fun S hS => heq2 S (Finset.mem_filter.mp hS).2
        _ = (C2.powerset.filter fun S => S.card = 2).card * (4 * C2.card + 10 + 5 * b) := by simp
        _ ≤ C2.card ^ 2 * (4 * C2.card + 10 + 5 * b) :=
            Nat.mul_le_mul_right _ hcard_eq2_types
    have hV_le : V_keep.card ≤ 60 * (b + 1) * 2 ^ C.card := by
      have h1 := Finset.card_le_card hV_sub
      have h2 := Finset.card_union_le
        (C2 ∪ (C2.powerset.filter fun S => 3 ≤ S.card).biUnion
          fun S => V_keep ∩ vcTypeClass G2 C2 S)
        ((C2.powerset.filter fun S => S.card = 2).biUnion
          fun S => V_keep ∩ vcTypeClass G2 C2 S)
      have h3 := Finset.card_union_le C2
        ((C2.powerset.filter fun S => 3 ≤ S.card).biUnion
          fun S => V_keep ∩ vcTypeClass G2 C2 S)
      have har := vc_kernel_arith C2.card b
      have hpow : 2 ^ C2.card ≤ 2 ^ C.card := Nat.pow_le_pow_right (by norm_num) hC2_le
      nlinarith
    have hE_le : G'.edgeFinset.card ≤ C.card * V_keep.card := by
      let C' : Finset (Fin V_keep.card) := Finset.univ.filter fun i => (eFin i).1 ∈ C2
      have hC'_vc : G'.IsVertexCover (C' : Set (Fin V_keep.card)) := fun i j hij => by
        rcases hC2_vc hij with hi | hj
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hC'_le : C'.card ≤ C.card := by
        have hsub : C'.image (fun i => (eFin i).1) ⊆ C2 := fun x hx => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2
        have hinj : Function.Injective (fun i : Fin V_keep.card => (eFin i).1) :=
          Subtype.val_injective.comp eFin.injective
        rw [← Finset.card_image_of_injective C' hinj]
        exact (Finset.card_le_card hsub).trans hC2_le
      have hcardE := card_edgeFinset_le_vc_mul_card G' C' hC'_vc
      simp only [Fintype.card_fin] at hcardE
      exact hcardE.trans (Nat.mul_le_mul_right _ hC'_le)
    exact ⟨V_keep.card, G', b, β', le_rfl, hV_le, hE_le.trans (le_max_right _ _), hdraw_iff⟩

/-- **Theorem 3 (`theorem:vertex_cover`, `main.tex:719`, parameterized by `vcn G`)**:
Every instance `(G, b, β)` admits an equivalent kernel `(G', b', β')` on `Fin N` with `b' ≤ b`,
`N ≤ 60 * (b + 1) * 2 ^ vcn G`, and `G'.edgeFinset.card ≤ max 15 (vcn G * N)`. -/
theorem exists_vc_kernel {V : Type*} [Finite V] (G : SimpleGraph V) (b : ℕ) (β : Sym2 V → Fin 4) :
    ∃ (N : ℕ) (G' : SimpleGraph (Fin N)) (b' : ℕ) (β' : Sym2 (Fin N) → Fin 4),
      let _ : DecidableRel G'.Adj := Classical.decRel _
      b' ≤ b ∧
      N ≤ 60 * (b + 1) * 2 ^ vcn G ∧
      G'.edgeFinset.card ≤ max 15 (vcn G * N) ∧
      (HasBRACDrawing G' b' β' ↔ HasBRACDrawing G b β) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨C, hC_vc, hC_card⟩ := exists_finset_isVertexCover_card_eq_vcn G
  rw [← hC_card]
  exact exists_vc_kernel_of_vc G C hC_vc b β

/-! ### 4. Theorem 4 (Neighborhood-Diversity Kernel, `main.tex:812`) -/

/-- Structural twin-partition vertex cover: from a minimum twin partition `P : Fin d → Set V`,
taking all clique parts plus each smaller independent part of an adjacent pair yields a vertex
cover `C` whose complement `V \ C` has at most `d` distinct vertex-cover types, and if `G` admits
a `b`-bend `β`-restricted RAC drawing then `C.card ≤ 5 * d + b`. -/
private theorem exists_twinPartition_vc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) (β : Sym2 V → Fin 4) :
    ∃ (C : Finset V),
      G.IsVertexCover (C : Set V) ∧
      ((Finset.univ \ C).image (vcType G C)).card ≤ G.neighborhoodDiversity ∧
      (HasBRACDrawing G b β → C.card ≤ 5 * G.neighborhoodDiversity + b) := by
  classical
  obtain ⟨P, hP, _⟩ := G.exists_isTwinPartition_neighborhoodDiversity
  let d := G.neighborhoodDiversity
  let S : Fin d → Finset V := fun i => (P i).toFinset
  have hS_mem : ∀ i v, v ∈ S i ↔ v ∈ P i := fun i v => Set.mem_toFinset
  have hS_disj : ∀ {i j : Fin d}, i ≠ j → Disjoint (S i) (S j) := fun {i j} hij =>
    Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      Set.disjoint_left.mp (hP.disjoint hij) ((hS_mem i v).mp hv₁) ((hS_mem j v).mp hv₂)
  let ltPart : Fin d → Fin d → Prop := fun i j =>
    (S i).card < (S j).card ∨ ((S i).card = (S j).card ∧ i.val < j.val)
  have hlt_tot : ∀ i j, i ≠ j → ltPart i j ∨ ltPart j i := fun i j hne => by
    rcases lt_trichotomy (S i).card (S j).card with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hi | hj
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hj⟩)
    · exact Or.inr (Or.inl h)
  let isIndepPartner (i j : Fin d) : Prop :=
    ¬ G.IsClique (P j) ∧ i ≠ j ∧ (∀ u ∈ S i, ∀ v ∈ S j, G.Adj u v) ∧ ltPart i j
  let inCover (i : Fin d) : Prop :=
    G.IsClique (P i) ∨ (∃ j : Fin d, isIndepPartner i j)
  let coverParts : Finset (Fin d) := Finset.univ.filter inCover
  let C : Finset V := coverParts.biUnion S
  have hC_vc : G.IsVertexCover (C : Set V) := by
    intro u v hadj
    obtain ⟨i, hi, _⟩ := hP.exists_unique_mem u
    obtain ⟨j, hj, _⟩ := hP.exists_unique_mem v
    have huS : u ∈ S i := (hS_mem i u).mpr hi
    have hvS : v ∈ S j := (hS_mem j v).mpr hj
    have hmemC : ∀ k, inCover k → ∀ w ∈ S k, w ∈ C := fun k hk w hw =>
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, hw⟩
    by_cases hij : i = j
    · subst hij
      have hcl : G.IsClique (P i) := by
        rcases (hP.isTwinClass i).isClique_or_isIndepSet with hc | hind
        · exact hc
        · exact absurd hadj (hind hi hj hadj.ne)
      exact Or.inl (hmemC i (Or.inl hcl) u huS)
    · by_cases hci : G.IsClique (P i)
      · exact Or.inl (hmemC i (Or.inl hci) u huS)
      · by_cases hcj : G.IsClique (P j)
        · exact Or.inr (hmemC j (Or.inl hcj) v hvS)
        · have hall : ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y := by
            rcases (hP.isTwinClass i).adj_between_disjoint (hP.isTwinClass j)
                (hP.disjoint hij) with h | h
            · exact fun x hx y hy => h ((hS_mem i x).mp hx) ((hS_mem j y).mp hy)
            · exact absurd hadj (h hi hj)
          rcases hlt_tot i j hij with hlt | hlt
          · exact Or.inl (hmemC i (Or.inr ⟨j, hcj, hij, hall, hlt⟩) u huS)
          · exact Or.inr (hmemC j (Or.inr ⟨i, hci, Ne.symm hij,
              fun x hx y hy => (hall y hy x hx).symm, hlt⟩) v hvS)
  -- At most `d` distinct `vcType G C w` for `w ∉ C`, since vertices in the same `P i` (with
  -- `¬ inCover i`, hence an independent set) share the exact same neighborhood in `C`.
  have htypes_le : ((Finset.univ \ C).image (vcType G C)).card ≤ d := by
    let partOf : V → Fin d := fun v => Classical.choose (hP.exists_unique_mem v)
    have hpart_mem : ∀ v, v ∈ P (partOf v) := fun v =>
      (Classical.choose_spec (hP.exists_unique_mem v)).1
    have hsame_type : ∀ {u v : V}, u ∉ C → v ∉ C → partOf u = partOf v →
        vcType G C u = vcType G C v := by
      intro u v huC hvC heq
      by_cases huv : u = v
      · subst huv; rfl
      · ext c
        simp only [mem_vcType_iff]
        constructor <;> rintro ⟨hcC, hadj⟩
        · refine ⟨hcC, ?_⟩
          have hne_cu : c ≠ u := fun h => huC (h ▸ hcC)
          have hne_cv : c ≠ v := fun h => hvC (h ▸ hcC)
          have htwin := (SimpleGraph.isTwinClass_iff.mp (hP.isTwinClass (partOf u)))
            (hpart_mem u) (heq ▸ hpart_mem v) huv
          exact (htwin.adj_iff hne_cu hne_cv).mp hadj
        · refine ⟨hcC, ?_⟩
          have hne_cu : c ≠ u := fun h => huC (h ▸ hcC)
          have hne_cv : c ≠ v := fun h => hvC (h ▸ hcC)
          have htwin := (SimpleGraph.isTwinClass_iff.mp (hP.isTwinClass (partOf u)))
            (hpart_mem u) (heq ▸ hpart_mem v) huv
          exact (htwin.adj_iff hne_cu hne_cv).mpr hadj
    -- Surjection from a subset of `Fin d` onto `(Finset.univ \ C).image (vcType G C)`.
    let usedParts : Finset (Fin d) := (Finset.univ \ C).image partOf
    let typeOfPart : Fin d → Finset V := fun i =>
      if h : ∃ v ∈ Finset.univ \ C, partOf v = i then vcType G C (Classical.choose h) else ∅
    have hsub : (Finset.univ \ C).image (vcType G C) ⊆ usedParts.image typeOfPart := by
      intro T hT
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
      have hex : ∃ w ∈ Finset.univ \ C, partOf w = partOf v := ⟨v, hv, rfl⟩
      refine Finset.mem_image.mpr ⟨partOf v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩
      simp only [typeOfPart, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      exact hsame_type (Finset.mem_sdiff.mp hspec.1).2 (Finset.mem_sdiff.mp hv).2 hspec.2
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by simpa [Fintype.card_fin] using Finset.card_le_univ usedParts))
  -- If `HasBRACDrawing G b β`, bound `C.card ≤ 5 * d + b` identically to Lemma 8.
  have hC_bound : HasBRACDrawing G b β → C.card ≤ 5 * d + b := by
    intro hdraw
    obtain ⟨D, hDbrac⟩ := (hasBRACDrawing_iff _ _ _).mp hdraw
    let B : Fin d → Finset G.edgeSet := fun i =>
      if G.IsClique (P i) then bentEdgesIn D (S i)
      else if h : ∃ j : Fin d, isIndepPartner i j then
        bentEdgesBetween D (S i) (S (Classical.choose h))
      else ∅
    have hB_sub : ∀ i, B i ⊆ bentEdgeFinset D := fun i => by
      dsimp only [B]; split_ifs
      · exact fun e he => ((mem_bentEdgesIn_iff D _ e).mp he).1
      · exact fun e he => ((mem_bentEdgesBetween_iff D _ _ e).mp he).1
      · exact Finset.empty_subset _
    have hB_disj : Pairwise fun i j : Fin d => Disjoint (B i) (B j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e hei hej
      have hmem_of_in : ∀ k, ∀ v ∈ e.1, e ∈ bentEdgesIn D (S k) → v ∈ S k := fun k v hv he =>
        ((mem_bentEdgesIn_iff D (S k) e).mp he).2 v hv
      have hdisj_in_other : ∀ k₁ k₂, k₁ ≠ k₂ → e ∈ bentEdgesIn D (S k₁) →
          (∀ h : ∃ l, isIndepPartner k₂ l, e ∉ bentEdgesBetween D (S k₂) (S (Classical.choose h))) ∧
          e ∉ bentEdgesIn D (S k₂) := by
        intro k₁ k₂ hne he1
        refine ⟨fun h he2 => ?_, fun he2 => ?_⟩
        · obtain ⟨_, ⟨a, ha, hae⟩, _⟩ := (mem_bentEdgesBetween_iff D _ _ e).mp he2
          exact Finset.disjoint_left.mp (hS_disj hne) (hmem_of_in k₁ a hae he1) ha
        · rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a c =>
            exact Finset.disjoint_left.mp (hS_disj hne)
              (hmem_of_in k₁ a (Sym2.mem_mk_left a c) he1)
              (hmem_of_in k₂ a (Sym2.mem_mk_left a c) he2)
      dsimp only [B] at hei hej
      split_ifs at hei with hci hi_ex
      · split_ifs at hej with hcj hj_ex
        · exact (hdisj_in_other i j hij hei).2 hej
        · exact (hdisj_in_other i j hij hei).1 hj_ex hej
        · exact Finset.notMem_empty e hej
      · split_ifs at hej with hcj hj_ex
        · exact (hdisj_in_other j i (Ne.symm hij) hej).1 hi_ex hei
        · obtain ⟨_, ⟨a₁, ha₁, ha₁e⟩, ⟨b₁, hb₁, hb₁e⟩⟩ := (mem_bentEdgesBetween_iff D _ _ e).mp hei
          obtain ⟨_, ⟨a₂, ha₂, ha₂e⟩, ⟨b₂, hb₂, hb₂e⟩⟩ := (mem_bentEdgesBetween_iff D _ _ e).mp hej
          have hspec_i := Classical.choose_spec hi_ex
          have hspec_j := Classical.choose_spec hj_ex
          have hne_a12 : a₁ ≠ a₂ := fun h =>
            Finset.disjoint_left.mp (hS_disj hij) ha₁ (h ▸ ha₂)
          have hpair : s(a₁, b₁) = e.1 ∧ s(a₂, b₂) = e.1 := by
            have hne1 : a₁ ≠ b₁ := fun h =>
              Finset.disjoint_left.mp (hS_disj hspec_i.2.1) ha₁ (h ▸ hb₁)
            have hne2 : a₂ ≠ b₂ := fun h =>
              Finset.disjoint_left.mp (hS_disj hspec_j.2.1) ha₂ (h ▸ hb₂)
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ x y =>
              constructor
              · rcases Sym2.mem_iff.mp ha₁e with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hb₁e with rfl | rfl
                · exact (hne1 rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hne1 rfl).elim
              · rcases Sym2.mem_iff.mp ha₂e with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hb₂e with rfl | rfl
                · exact (hne2 rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hne2 rfl).elim
          have hsym := Sym2.eq_iff.mp (hpair.1.trans hpair.2.symm)
          rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hne_a12 h1
          · have hj_eq : Classical.choose hi_ex = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj hne) hb₁ (h2 ▸ ha₂)
            have hi_eq : Classical.choose hj_ex = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj hne) hb₂ (h1 ▸ ha₁)
            have hlt1 := hj_eq ▸ hspec_i.2.2.2
            have hlt2 := hi_eq ▸ hspec_j.2.2.2
            rcases hlt1 with hlt1 | ⟨he1, hl1⟩ <;> rcases hlt2 with hlt2 | ⟨he2, hl2⟩ <;> omega
        · exact Finset.notMem_empty e hej
      · exact Finset.notMem_empty e hei
    have hpart_le : ∀ i ∈ coverParts, (S i).card ≤ 5 + (B i).card := by
      intro i hi
      have hic := (Finset.mem_filter.mp hi).2
      dsimp only [B]
      by_cases hci : G.IsClique (P i)
      · simp only [hci, ↓reduceIte]
        exact card_clique_le_five_add_bent hDbrac.rac (S i) (fun a ha b hb hne =>
          hci ((hS_mem i a).mp ha) ((hS_mem i b).mp hb) hne)
      · simp only [hci, ↓reduceIte]
        have hi_ex : ∃ j : Fin d, isIndepPartner i j := hic.resolve_left hci
        simp only [hi_ex, ↓reduceDIte]
        set j := Classical.choose hi_ex
        have hspec : isIndepPartner i j := Classical.choose_spec hi_ex
        by_cases hle3 : (S i).card ≤ 3
        · omega
        · have hge4 : 4 ≤ (S i).card := by omega
          have hcard_le : (S i).card ≤ (S j).card := by
            rcases hspec.2.2.2 with h | ⟨h, _⟩ <;> omega
          have hbip := card_bipartite_le_of_complete_bipartite hDbrac.rac (hS_disj hspec.2.1.symm)
            (fun a ha b hb => (hspec.2.2.1 b hb a ha).symm) (by omega : 3 ≤ (S j).card)
          have hsym : bentEdgesBetween D (S j) (S i) = bentEdgesBetween D (S i) (S j) := by
            ext e; simp [mem_bentEdgesBetween_iff, and_comm]
          rw [hsym] at hbip
          have hmax : max 2 (7 - (S j).card) ≤ 3 := by omega
          omega
    calc C.card ≤ ∑ i ∈ coverParts, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ coverParts, (5 + (B i).card) := Finset.sum_le_sum hpart_le
      _ = 5 * coverParts.card + ∑ i ∈ coverParts, (B i).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 5 * d + (coverParts.biUnion B).card := by
          rw [Finset.card_biUnion (fun i _ j _ hij => hB_disj hij)]
          exact Nat.add_le_add_right
            (Nat.mul_le_mul_left 5
              (by simpa [Fintype.card_fin] using Finset.card_le_univ coverParts)) _
      _ ≤ 5 * d + (bentEdgeFinset D).card :=
          Nat.add_le_add_left
            (Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hB_sub i)) _
      _ ≤ 5 * d + D.totalBends := Nat.add_le_add_left (card_bentEdgeFinset_le_totalBends D) _
      _ ≤ 5 * d + b := Nat.add_le_add_left hDbrac.total_le _
  exact ⟨C, hC_vc, htypes_le, hC_bound⟩

/-- **Theorem 4 (`main.tex:812`, neighborhood-diversity kernel)**:
Every instance `(G, b, β)` with `d = G.neighborhoodDiversity` admits an equivalent kernel
`(G', b', β')` on `Fin N` with `b' ≤ b`, polynomial vertex bound
`N ≤ 25 * (d + 1) ^ 2 + 10 * b * (d + 1)`, and total size
`N + G'.edgeFinset.card ≤ 2000 * (b + 1) ^ 2 * (d + 1) * 2 ^ d` (matching `main.tex:813`). -/
theorem exists_nd_kernel {V : Type*} [Finite V] (G : SimpleGraph V) (b : ℕ) (β : Sym2 V → Fin 4) :
    let d := G.neighborhoodDiversity
    ∃ (N : ℕ) (G' : SimpleGraph (Fin N)) (b' : ℕ) (β' : Sym2 (Fin N) → Fin 4),
      let _ : DecidableRel G'.Adj := Classical.decRel _
      b' ≤ b ∧
      N ≤ 25 * (d + 1) ^ 2 + 10 * b * (d + 1) ∧
      N + G'.edgeFinset.card ≤ 2000 * (b + 1) ^ 2 * (d + 1) * 2 ^ d ∧
      (HasBRACDrawing G' b' β' ↔ HasBRACDrawing G b β) := by
  classical
  let _ := Fintype.ofFinite V
  set d := G.neighborhoodDiversity
  obtain ⟨C, hC_vc, htypes_le, hC_bound⟩ := exists_twinPartition_vc G b β
  by_cases hbig : 5 * d + b < C.card
  · -- Impossible to draw `G` with `b` bends: return trivial constant-size no-instance `K_6`.
    refine ⟨6, SimpleGraph.completeGraph (Fin 6), 0, fun _ => 0, Nat.zero_le _, ?_, ?_, ?_⟩
    · nlinarith
    · let _ : DecidableRel (SimpleGraph.completeGraph (Fin 6)).Adj := Classical.decRel _
      have h15 : (SimpleGraph.completeGraph (Fin 6)).edgeFinset.card = 15 := by
        convert (show (@SimpleGraph.edgeFinset _ (SimpleGraph.completeGraph (Fin 6))
          (@SimpleGraph.fintypeEdgeSet _ _ Sym2.instFintype
            (SimpleGraph.Top.adjDecidable (Fin 6)))).card = 15 by decide)
      have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hb1 : 1 ≤ (b + 1) ^ 2 := by nlinarith
      have hd1 : 1 ≤ d + 1 := by omega
      have hprod : 1 ≤ (b + 1) ^ 2 * (d + 1) * 2 ^ d :=
        Nat.mul_pos (Nat.mul_pos hb1 hd1) hpow
      nlinarith
    · exact iff_of_false not_hasBRACDrawing_K6 fun h => by have := hC_bound h; omega
  · push Not at hbig
    -- Pass to 2-core `G2` with `C2 = C ∩ V2` (preserving `≤ d` nonempty types in `V2 \ C2`!).
    let V2 : Finset V := twoCoreVerts G
    let G2 : SimpleGraph (V2 : Set V) := G.induce (V2 : Set V)
    let β2 : Sym2 (V2 : Set V) → Fin 4 := fun e => β (Sym2.map Subtype.val e)
    have h2core_iff : HasBRACDrawing G2 b β2 ↔ HasBRACDrawing G b β :=
      hasBRACDrawing_twoCore_iff
    let C2 : Finset (V2 : Set V) := Finset.univ.filter fun x => x.1 ∈ C
    have hC2_vc : G2.IsVertexCover (C2 : Set (V2 : Set V)) := fun x y hxy => by
      rcases hC_vc hxy with hx | hy
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    have hC2_le : C2.card ≤ 5 * d + b := by
      have hsub : C2.image Subtype.val ⊆ C := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hy).2
      rw [← Finset.card_image_of_injective C2 Subtype.val_injective]
      exact (Finset.card_le_card hsub).trans hbig
    -- The number of nonempty types in `V2 \ C2` is at most `d`.
    let Types2 : Finset (Finset (V2 : Set V)) := (Finset.univ \ C2).image (vcType G2 C2)
    have hTypes2_le : Types2.card ≤ d := by
      -- Map each `S : Finset V` in `(Finset.univ \ C).image (vcType G C)` to `S ∩ V2` (lifted).
      let restrict : Finset V → Finset (V2 : Set V) := fun S =>
        Finset.univ.filter fun c => c.1 ∈ S
      have hsub : Types2 ⊆ ((Finset.univ \ C).image (vcType G C)).image restrict := by
        intro S2 hS2
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hS2
        have hwC : w.1 ∉ C := fun hc => (Finset.mem_sdiff.mp hw).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        refine Finset.mem_image.mpr ⟨vcType G C w.1,
          Finset.mem_image.mpr ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwC⟩, rfl⟩, ?_⟩
        ext c
        simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and, mem_vcType_iff, C2]
        rfl
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans htypes_le)
    rcases vc_twoCore_trim G2 (two_le_degree_twoCore G) C2 hC2_vc b β2 with hno |
        ⟨V_keep, hC2_sub, hiff, hge3, heq2, hmin2⟩
    · refine ⟨6, SimpleGraph.completeGraph (Fin 6), 0, fun _ => 0, Nat.zero_le _, ?_, ?_, ?_⟩
      · nlinarith
      · let _ : DecidableRel (SimpleGraph.completeGraph (Fin 6)).Adj := Classical.decRel _
        have h15 : (SimpleGraph.completeGraph (Fin 6)).edgeFinset.card = 15 := by
          convert (show (@SimpleGraph.edgeFinset _ (SimpleGraph.completeGraph (Fin 6))
            (@SimpleGraph.fintypeEdgeSet _ _ Sym2.instFintype
              (SimpleGraph.Top.adjDecidable (Fin 6)))).card = 15 by decide)
        have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hb1 : 1 ≤ (b + 1) ^ 2 := by nlinarith
        have hd1 : 1 ≤ d + 1 := by omega
        have hprod : 1 ≤ (b + 1) ^ 2 * (d + 1) * 2 ^ d :=
          Nat.mul_pos (Nat.mul_pos hb1 hd1) hpow
        nlinarith
      · exact iff_of_false not_hasBRACDrawing_K6 (fun h => hno (h2core_iff.mpr h))
    · let eFin : Fin V_keep.card ≃ (V_keep : Set (V2 : Set V)) :=
        (Fintype.equivFinOfCardEq (by simp)).symm
      let G' : SimpleGraph (Fin V_keep.card) :=
        SimpleGraph.comap eFin (G2.induce (V_keep : Set (V2 : Set V)))
      let β' : Sym2 (Fin V_keep.card) → Fin 4 :=
        fun e => β2 (Sym2.map (Subtype.val ∘ eFin) e)
      let isoG : G' ≃g G2.induce (V_keep : Set (V2 : Set V)) :=
        { toEquiv := eFin
          map_rel_iff' := Iff.rfl }
      have hdraw_iff : HasBRACDrawing G' b β' ↔ HasBRACDrawing G b β := by
        have hβ_eq : β' = fun e => (fun e' => β2 (Sym2.map Subtype.val e')) (Sym2.map isoG e) := by
          funext e
          simp only [β', isoG, Sym2.map_map]
          rfl
        rw [hβ_eq]
        exact (hasBRACDrawing_iso_iff isoG).trans (hiff.trans h2core_iff)
      -- Bound `V_keep.card` using `Types2.card ≤ d`: each type in `Types2` has at most
      -- `4 * C2.card + 10 + 5 * b` kept vertices!
      have hV_sub : V_keep ⊆ C2 ∪ Types2.biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S := by
        intro x hx
        by_cases hxC : x ∈ C2
        · exact Finset.mem_union_left _ hxC
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨vcType G2 C2 x, Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              hxC⟩, rfl⟩, Finset.mem_inter.mpr ⟨hx, (mem_vcTypeClass_iff G2 C2 _ x).mpr
              ⟨hxC, rfl⟩⟩⟩)
      have hper_type : ∀ S ∈ Types2,
          (V_keep ∩ vcTypeClass G2 C2 S).card ≤ 4 * C2.card + 10 + 5 * b := by
        intro S hS
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hS
        have hwC := (Finset.mem_sdiff.mp hw).2
        have hge2 : 2 ≤ (vcType G2 C2 w).card := by
          have hsub : G2.neighborFinset w ⊆ vcType G2 C2 w := fun x hx => by
            have hadj := (SimpleGraph.mem_neighborFinset G2 w x).mp hx
            exact (mem_vcType_iff G2 C2 w x).mpr ⟨(hC2_vc hadj).resolve_left hwC, hadj⟩
          have hd2 := two_le_degree_twoCore G w
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd2
          exact hd2.trans (Finset.card_le_card hsub)
        rcases eq_or_lt_of_le hge2 with h2 | hgt2
        · exact heq2 _ h2.symm
        · exact (hge3 _ hgt2).trans (by omega)
      have hV_le_raw : V_keep.card ≤ C2.card + d * (4 * C2.card + 10 + 5 * b) := by
        calc V_keep.card
            ≤ (C2 ∪ Types2.biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S).card :=
              Finset.card_le_card hV_sub
          _ ≤ C2.card + (Types2.biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S).card :=
              Finset.card_union_le _ _
          _ ≤ C2.card + ∑ S ∈ Types2, (V_keep ∩ vcTypeClass G2 C2 S).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ C2.card + ∑ _S ∈ Types2, (4 * C2.card + 10 + 5 * b) :=
              Nat.add_le_add_left (Finset.sum_le_sum hper_type) _
          _ = C2.card + Types2.card * (4 * C2.card + 10 + 5 * b) := by simp
          _ ≤ C2.card + d * (4 * C2.card + 10 + 5 * b) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hTypes2_le) _
      have hV_le : V_keep.card ≤ 25 * (d + 1) ^ 2 + 10 * b * (d + 1) := by
        have hstep : C2.card + d * (4 * C2.card + 10 + 5 * b) ≤
            (5 * d + b) + d * (4 * (5 * d + b) + 10 + 5 * b) := by nlinarith
        nlinarith
      have hE_le : G'.edgeFinset.card ≤ (5 * d + b) * V_keep.card := by
        let C' : Finset (Fin V_keep.card) := Finset.univ.filter fun i => (eFin i).1 ∈ C2
        have hC'_vc : G'.IsVertexCover (C' : Set (Fin V_keep.card)) := fun i j hij => by
          rcases hC2_vc hij with hi | hj
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have hC'_le : C'.card ≤ 5 * d + b := by
          have hsub : C'.image (fun i => (eFin i).1) ⊆ C2 := fun x hx => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2
          have hinj : Function.Injective (fun i : Fin V_keep.card => (eFin i).1) :=
            Subtype.val_injective.comp eFin.injective
          rw [← Finset.card_image_of_injective C' hinj]
          exact (Finset.card_le_card hsub).trans hC2_le
        have hcardE := card_edgeFinset_le_vc_mul_card G' C' hC'_vc
        simp only [Fintype.card_fin] at hcardE
        exact hcardE.trans (Nat.mul_le_mul_right _ hC'_le)
      have hTot_le : V_keep.card + G'.edgeFinset.card ≤
          2000 * (b + 1) ^ 2 * (d + 1) * 2 ^ d := by
        have hsq_pow : (d + 1) ^ 2 ≤ 4 * 2 ^ d := by
          induction d with
          | zero => norm_num
          | succ n ih =>
            rcases n with _ | _ | _ | _ | n
            · norm_num
            · norm_num
            · norm_num
            · norm_num
            · have : (n + 4 + 2) ^ 2 ≤ 2 * (n + 4 + 1) ^ 2 := by
                calc (n + 4 + 2) ^ 2 = n ^ 2 + 12 * n + 36 := by ring
                  _ ≤ 2 * n ^ 2 + 20 * n + 50 := by omega
                  _ = 2 * (n + 4 + 1) ^ 2 := by ring
              calc (n + 4 + 2) ^ 2 ≤ 2 * (n + 4 + 1) ^ 2 := this
                _ ≤ 2 * (4 * 2 ^ (n + 4)) := Nat.mul_le_mul_left 2 ih
                _ = 4 * 2 ^ (n + 4 + 1) := by ring
        have h1 : V_keep.card + G'.edgeFinset.card ≤ (5 * d + b + 1) * V_keep.card := by nlinarith
        have h2 : 5 * d + b + 1 ≤ 5 * (b + 1) * (d + 1) := by nlinarith
        have h3 : V_keep.card ≤ 25 * (b + 1) * (d + 1) ^ 2 := by nlinarith
        have h4 : (5 * d + b + 1) * V_keep.card ≤
            (5 * (b + 1) * (d + 1)) * (25 * (b + 1) * (d + 1) ^ 2) :=
          Nat.mul_le_mul h2 h3
        have h5 : (5 * (b + 1) * (d + 1)) * (25 * (b + 1) * (d + 1) ^ 2) =
            125 * (b + 1) ^ 2 * (d + 1) * (d + 1) ^ 2 := by ring
        have h6 : 125 * (b + 1) ^ 2 * (d + 1) * (d + 1) ^ 2 ≤
            125 * (b + 1) ^ 2 * (d + 1) * (4 * 2 ^ d) :=
          Nat.mul_le_mul_left _ hsq_pow
        nlinarith
      exact ⟨V_keep.card, G', b, β', le_rfl, hV_le, hTot_le, hdraw_iff⟩

end Papers.arxiv_2308_10600
