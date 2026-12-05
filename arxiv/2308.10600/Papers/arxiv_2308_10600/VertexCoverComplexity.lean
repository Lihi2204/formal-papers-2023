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

public import Papers.arxiv_2308_10600.VertexCoverTrimAlg

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Vertex-Cover Kernelization and Corollary 2 (`main.tex:735`)

Constructs the explicit polynomial-time kernelization `vcKernel` for `BRAC` parameterized by
`vcn(G) + b` on multi-tape Turing machines, establishing `IsKernelization`, `HasKernel`,
`BRAC ∈ FPT encBRAC vcBendParam`, and **Corollary 2** (`main.tex:735`).

## Main definitions

* `approxVCStep`, `approxVC`, `vcKernel`, `vcKernelSizeBound`: polynomial-time greedy
  2-approximate vertex-cover kernelization.

## Main results

* `vcKernel_polyTime`, `vcKernel_mem_iff`, `numEdges_vcKernel_le`, `vcKernel_isKernelization`,
  `brac_hasKernel_vc`, `brac_mem_FPT_vc`.
* `brac_decidableInTimeO_vc` (**Corollary 2**, `main.tex:735`):
  `2 ^ (2 ^ O(vc(G) + log b)) + poly(|enc|)` deterministic multi-tape TM time bound.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Complexity Cslib.Polygonal Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

private theorem length_encList_perm' {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (encList enc l₁).length = (encList enc l₂).length := by
  rw [length_encList, length_encList]
  exact (hp.map fun a => 2 * (enc a).length + 1).sum_eq

private theorem vcn_le_card_vertices {V : Type*} [Fintype V] (G : SimpleGraph V) :
    vcn G ≤ Fintype.card V := by
  have hvc : G.IsVertexCover ((Finset.univ : Finset V) : Set V) := fun u _ _ =>
    Or.inl (Finset.mem_univ u)
  simpa using vcn_le_card_of_isVertexCover hvc

/-! ### 1. Polynomial-Time 2-Approximate Vertex Cover (`approxVC`) and `vcKernel` -/

/-- One greedy maximal-matching step for 2-approximate vertex cover on `G`. -/
@[expose] def approxVCStep (G : Cslib.Complexity.Graph) (C : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  if listMemNat G.vertices e.1 && listMemNat G.vertices e.2 &&
      decide (e.1 ≠ e.2) && G.adjBool e.1 e.2 &&
      !(listMemNat C e.1) && !(listMemNat C e.2) then
    e.1 :: e.2 :: C
  else C

/-- Polynomial-time 2-approximate vertex cover of `G`. -/
@[expose] def approxVC (G : Cslib.Complexity.Graph) : List ℕ :=
  G.edges.foldl (approxVCStep G) []

/-- Polynomial-time vertex-cover kernelization of `BRAC` (`main.tex:719-737`). -/
@[expose] def vcKernel (inst : BRACInstance) : BRACInstance :=
  vcTrimInstance inst (approxVC inst.graph)

section ApproxVCPolyTime

private theorem listMemNat_pt {γ : Type} {enc : γ ↪ List Bool}
    {L : γ → List ℕ} {x : γ → ℕ}
    (hL : ComputableInPolyTime L enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => listMemNat (L a) (x a)) enc encBool :=
  listMemNat_polyTime hL hx

private theorem approxVCStep_polyTime :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => approxVCStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) (encList encNat) := by
  unfold approxVCStep
  let encIn := encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.1.1)
      encIn encGraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hC : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.1.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have he1 : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.2.1)
      encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have he2 : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.2.2)
      encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hV : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.1.1.vertices)
      encIn (encList encNat) := by
    polytime
  have hm1 := listMemNat_pt hV he1
  have hm2 := listMemNat_pt hV he2
  have hc1 := listMemNat_pt hC he1
  have hc2 := listMemNat_pt hC he2
  have hcond : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
        listMemNat p.1.1.vertices p.2.1 && listMemNat p.1.1.vertices p.2.2 &&
          decide (p.2.1 ≠ p.2.2) && p.1.1.adjBool p.2.1 p.2.2 &&
          !(listMemNat p.1.2 p.2.1) && !(listMemNat p.1.2 p.2.2))
      encIn encBool := by
    polytime
  have hthen : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => p.2.1 :: p.2.2 :: p.1.2)
      encIn (encList encNat) :=
    (cons encNat).comp (he1.prod ((cons encNat).comp (he2.prod hC)))
  exact ComputableInPolyTime.ite hcond hthen hC

/-- `approxVC` is computable in polynomial time. -/
theorem approxVC_polyTime {γ : Type} {enc : γ ↪ List Bool} {G : γ → Cslib.Complexity.Graph}
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => approxVC (G x)) enc (encList encNat) := by
  unfold approxVC
  have hdv : ComputableInPolyTime (fun x => (G x).distinctVertices) enc (encList encNat) := by
    polytime
  have hedges : ComputableInPolyTime (fun x => (G x).edges) enc
      (encList (encPair encNat encNat)) := by
    polytime
  have hfold := foldlWith_spec
    (par := G) (list := fun x => (G x).edges)
    (init := fun _ => ([] : List ℕ))
    (step := fun g C e => approxVCStep g C e)
    hG hedges (const []) approxVCStep_polyTime
    (invariant := fun x _ C => C.Nodup ∧ ∀ u ∈ C, u ∈ (G x).distinctVertices)
    (fun _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩)
    (fun x _ C e _ hinv => by
      rcases hinv with ⟨hnd, hmem⟩
      unfold approxVCStep
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          listMemNat_eq_true_iff, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hv1, hv2⟩, hne⟩, _⟩, hnc1⟩, hnc2⟩
        refine ⟨List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_cons.mp h with heq | hc
            · exact hne heq
            · exact hnc1 hc,
          List.nodup_cons.mpr ⟨hnc2, hnd⟩⟩, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact Graph.mem_distinctVertices.mpr hv1
        · rcases List.mem_cons.mp hu' with rfl | hc
          · exact Graph.mem_distinctVertices.mpr hv2
          · exact hmem u hc
      · exact ⟨hnd, hmem⟩)
    (size := fun x => (encList encNat (G x).distinctVertices).length)
    hdv.polyBounded_length
    (fun x _ C _ hinv => by
      obtain ⟨L', hperm, hsub⟩ := hinv.1.subperm fun u hu => hinv.2 u hu
      rw [← length_encList_perm' encNat hperm]
      exact length_encList_sublist encNat hsub)
  exact hfold.1

/-- `vcKernel` is computable in polynomial time. -/
theorem vcKernel_polyTime : ComputableInPolyTime vcKernel encBRAC encBRAC :=
  vcTrimInstance_polyTime id' (approxVC_polyTime (encBRAC_graph_polyTime id'))

end ApproxVCPolyTime

/-- Correctness and 2-approximation guarantee of `approxVC G`. -/
private theorem approxVC_spec (G : Cslib.Complexity.Graph) :
    (approxVC G).Nodup ∧
    (∀ u ∈ approxVC G, u ∈ G.vertices) ∧
    (∀ u v : {w // w ∈ G.vertices}, G.induced.Adj u v → u.1 ∈ approxVC G ∨ v.1 ∈ approxVC G) ∧
    (approxVC G).length ≤ 2 * vcn G.induced := by
  classical
  have hgen : ∀ L : List (ℕ × ℕ),
      let C := L.foldl (approxVCStep G) []
      C.Nodup ∧ (∀ u ∈ C, u ∈ G.vertices) ∧
      (∀ e ∈ L, e.1 ∈ G.vertices → e.2 ∈ G.vertices → e.1 ≠ e.2 → G.toSimpleGraph.Adj e.1 e.2 →
        e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ K : Finset {w // w ∈ G.vertices}, G.induced.IsVertexCover (K : Set _) →
        C.length ≤ 2 * (K.filter fun v => v.1 ∈ C).card) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => by simp⟩
    | append_singleton L e ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set C := L.foldl (approxVCStep G) []
      obtain ⟨hnd, hsub, hcov, h2app⟩ := ih
      unfold approxVCStep
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          listMemNat_eq_true_iff, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hv1, hv2⟩, hne⟩, hadj⟩, hnc1⟩, hnc2⟩
        refine ⟨List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_cons.mp h with heq | hc
            · exact hne heq
            · exact hnc1 hc,
          List.nodup_cons.mpr ⟨hnc2, hnd⟩⟩, fun u hu => ?_, fun e' he' h1 h2 hne' hadj' => ?_,
          fun K hK => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact hv1
          · rcases List.mem_cons.mp hu' with rfl | hc
            · exact hv2
            · exact hsub u hc
        · rcases List.mem_append.mp he' with hL | hS
          · rcases hcov e' hL h1 h2 hne' hadj' with ha | hb
            · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
            · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
          · simp only [List.mem_singleton] at hS; subst hS
            exact Or.inl List.mem_cons_self
        · have hK_e : (⟨e.1, hv1⟩ : {w // w ∈ G.vertices}) ∈ K ∨ ⟨e.2, hv2⟩ ∈ K :=
            hK hadj
          have hsub_K : K.filter (fun v => v.1 ∈ C) ⊆ K.filter (fun v => v.1 ∈ e.1 :: e.2 :: C) :=
            fun v hv => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hv).1,
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Finset.mem_filter.mp hv).2)⟩
          have hcard_lt : (K.filter fun v => v.1 ∈ C).card <
              (K.filter fun v => v.1 ∈ e.1 :: e.2 :: C).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_K, fun heq => ?_⟩)
            rcases hK_e with h1 | h2
            · have hm : (⟨e.1, hv1⟩ : {w // w ∈ G.vertices}) ∈
                  K.filter (fun v => v.1 ∈ e.1 :: e.2 :: C) :=
                Finset.mem_filter.mpr ⟨h1, List.mem_cons_self⟩
              rw [← heq] at hm
              exact hnc1 (Finset.mem_filter.mp hm).2
            · have hm : (⟨e.2, hv2⟩ : {w // w ∈ G.vertices}) ∈
                  K.filter (fun v => v.1 ∈ e.1 :: e.2 :: C) :=
                Finset.mem_filter.mpr ⟨h2, List.mem_cons_of_mem _ List.mem_cons_self⟩
              rw [← heq] at hm
              exact hnc2 (Finset.mem_filter.mp hm).2
          have hprev := h2app K hK
          simp only [List.length_cons]
          omega
      · refine ⟨hnd, hsub, fun e' he' h1 h2 hne' hadj' => ?_, h2app⟩
        rcases List.mem_append.mp he' with hL | hS
        · exact hcov e' hL h1 h2 hne' hadj'
        · simp only [List.mem_singleton] at hS; subst hS
          by_contra hneither
          push Not at hneither
          apply hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            listMemNat_eq_true_iff, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
          exact ⟨⟨⟨⟨⟨h1, h2⟩, hne'⟩, hadj'⟩, hneither.1⟩, hneither.2⟩
  obtain ⟨hnd, hsub, hcov, h2app⟩ := hgen G.edges
  refine ⟨hnd, hsub, fun u v huv => ?_, ?_⟩
  · have hadj := Graph.toSimpleGraph_adj.mp huv
    rcases hadj.2 with h1 | h2
    · exact hcov (u.1, v.1) h1 u.2 v.2 hadj.1 huv
    · exact (hcov (v.1, u.1) h2 v.2 u.2 hadj.1.symm huv.symm).symm
  · obtain ⟨K, hK_vc, hK_card⟩ := exists_finset_isVertexCover_card_eq_vcn G.induced
    calc (approxVC G).length
        ≤ 2 * (K.filter fun v => v.1 ∈ approxVC G).card := h2app K hK_vc
      _ ≤ 2 * K.card := Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset _ _))
      _ = 2 * vcn G.induced := by rw [hK_card]

private theorem vc_arith_bound (k b : ℕ) :
    k + 2 ^ k * (4 + b) + k ^ 2 * (4 * k + 10 + 5 * b) ≤ 60 * (b + 1) * 2 ^ k := by
  have hk3 : k ^ 3 ≤ 4 * 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rcases lt_or_ge k 9 with hlt | hge
      · interval_cases k <;> decide
      · have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
          have : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
          nlinarith
        calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h1
          _ ≤ 2 * (4 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hk2 : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
  have hk2_sq : k ^ 2 ≤ 2 * 2 ^ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · decide
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have : k ^ 2 ≤ k ^ 3 := by nlinarith
      rcases lt_or_ge k 4 with hlt | hge
      · interval_cases k <;> decide
      · nlinarith
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  nlinarith

/-- Exact `BRAC` equivalence for `vcKernel`. -/
theorem vcKernel_mem_iff (inst : BRACInstance) : vcKernel inst ∈ BRAC ↔ inst ∈ BRAC :=
  (vcTrimInstance_spec inst (approxVC inst.graph) (approxVC_spec inst.graph).2.2.1).1

/-- Explicit vertex, edge, and encoding bounds for `vcKernel`. -/
private theorem vcKernel_bounds (inst : BRACInstance) :
    let vc := vcn inst.graph.induced
    let b := inst.b
    let Nmax := max 6 (60 * (b + 1) * 2 ^ (2 * vc))
    let Emax := max 15 (2 * vc * (60 * (b + 1) * 2 ^ (2 * vc)))
    Fintype.card {v // v ∈ (vcKernel inst).graph.vertices} ≤ Nmax ∧
    numEdges (vcKernel inst) ≤ Emax ∧
    (encBRAC (vcKernel inst)).length ≤ 100 * (Nmax + Emax + 1) ^ 2 + 2000 := by
  classical
  set vc := vcn inst.graph.induced
  set b := inst.b
  have hspec := vcTrimInstance_spec inst (approxVC inst.graph) (approxVC_spec inst.graph).2.2.1
  by_cases hover : vcTrimOverflow inst (approxVC inst.graph) = true
  · have hK : vcKernel inst = noInstanceBRAC := hspec.2.1 hover
    rw [hK]
    refine ⟨?_, ?_, ?_⟩
    · rw [noInstanceBRAC_card_vertices]; exact le_max_left _ _
    · rw [numEdges_noInstanceBRAC]; exact le_max_left _ _
    · exact length_encBRAC_noInstanceBRAC_le.trans (Nat.le_add_left _ _)
  · have hnot : vcTrimOverflow inst (approxVC inst.graph) = false := Bool.eq_false_iff.mpr hover
    obtain ⟨hN_raw, hE_raw, hlen_raw⟩ := hspec.2.2 hnot
    let V2S : Set {w // w ∈ inst.graph.vertices} := (twoCoreVerts inst.graph.induced : Set _)
    set G2 := inst.graph.induced.induce V2S
    set C2 : Finset V2S :=
      Finset.univ.filter fun v => v.1.1 ∈ approxVC inst.graph
    set T_used := (Finset.univ \ C2).image (vcType G2 C2)
    set N := (vcTrimKeptVerts inst (approxVC inst.graph)).length
    have hC2_le : C2.card ≤ 2 * vc := by
      have hnd := (approxVC_spec inst.graph).1
      have hlen_vc := (approxVC_spec inst.graph).2.2.2
      have hsub : C2.image (fun v : V2S => v.1.1) ⊆
          (approxVC inst.graph).toFinset := fun x hx => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      have hinj : Function.Injective (fun v : V2S => v.1.1) := fun a b h =>
        Subtype.ext (Subtype.ext h)
      rw [← Finset.card_image_of_injective C2 hinj]
      exact (Finset.card_le_card hsub).trans
        ((List.toFinset_card_of_nodup hnd).le.trans hlen_vc)
    have hT3_le : (T_used.filter fun S => 3 ≤ S.card).card ≤ 2 ^ C2.card := by
      have hsub : T_used.filter (fun S => 3 ≤ S.card) ⊆ C2.powerset := fun S hS => by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hS).1
        exact Finset.mem_powerset.mpr (vcType_subset G2 C2 v)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powerset])
    have hT2_le : (T_used.filter fun S => S.card = 2).card ≤ C2.card ^ 2 := by
      have hsub : T_used.filter (fun S => S.card = 2) ⊆
          (C2 ×ˢ C2).image fun p => ({p.1, p.2} : Finset V2S) := by
        intro S hS
        obtain ⟨hSu, hS2⟩ := Finset.mem_filter.mp hS
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hSu
        obtain ⟨a, c, _, hEq⟩ := Finset.card_eq_two.mp hS2
        have hSC := vcType_subset G2 C2 v
        exact Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr
          ⟨hSC (hEq.symm ▸ Finset.mem_insert_self a {c}),
           hSC (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩, hEq.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
        (by simp [Finset.card_product, sq]))
    have hN_le : N ≤ 60 * (b + 1) * 2 ^ (2 * vc) := by
      have har := vc_arith_bound C2.card b
      have hpow : 2 ^ C2.card ≤ 2 ^ (2 * vc) := Nat.pow_le_pow_right (by decide) hC2_le
      have h1 : (T_used.filter fun S => 3 ≤ S.card).card * (4 + b) ≤ 2 ^ C2.card * (4 + b) :=
        Nat.mul_le_mul_right _ hT3_le
      have h2 : (T_used.filter fun S => S.card = 2).card * (4 * C2.card + 10 + 5 * b) ≤
          C2.card ^ 2 * (4 * C2.card + 10 + 5 * b) := Nat.mul_le_mul_right _ hT2_le
      have h3 : 60 * (b + 1) * 2 ^ C2.card ≤ 60 * (b + 1) * 2 ^ (2 * vc) :=
        Nat.mul_le_mul_left _ hpow
      calc N ≤ C2.card + (T_used.filter fun S => 3 ≤ S.card).card * (4 + b) +
              (T_used.filter fun S => S.card = 2).card * (4 * C2.card + 10 + 5 * b) := hN_raw
        _ ≤ C2.card + 2 ^ C2.card * (4 + b) + C2.card ^ 2 * (4 * C2.card + 10 + 5 * b) :=
            Nat.add_le_add (Nat.add_le_add_left h1 _) h2
        _ ≤ 60 * (b + 1) * 2 ^ C2.card := har
        _ ≤ 60 * (b + 1) * 2 ^ (2 * vc) := h3
    have hE_le : numEdges (vcKernel inst) ≤ 2 * vc * (60 * (b + 1) * 2 ^ (2 * vc)) :=
      hE_raw.trans (Nat.mul_le_mul hC2_le hN_le)
    have hK_eq : vcKernel inst =
        rebuildKernelInstance inst (vcTrimKeptVerts inst (approxVC inst.graph)) := by
      unfold vcKernel; exact vcTrimInstance_of_overflow_false hnot
    have hcard_V : Fintype.card {v // v ∈ (vcKernel inst).graph.vertices} = N := by
      rw [hK_eq]
      exact rebuildKernelInstance_card_vertices inst _
    refine ⟨hcard_V.le.trans (hN_le.trans (le_max_right _ _)),
      hE_le.trans (le_max_right _ _), ?_⟩
    have hCN : C2.card * N ≤ max 15 (2 * vc * (60 * (b + 1) * 2 ^ (2 * vc))) :=
      (Nat.mul_le_mul hC2_le hN_le).trans (le_max_right _ _)
    have hN_m : N ≤ max 6 (60 * (b + 1) * 2 ^ (2 * vc)) := hN_le.trans (le_max_right _ _)
    exact hlen_raw.trans ((Nat.mul_le_mul_left 100
      (Nat.pow_le_pow_left (by omega) 2)).trans (Nat.le_add_right _ _))

/-- Edge count bound for `vcKernel`. -/
theorem numEdges_vcKernel_le (inst : BRACInstance) :
    numEdges (vcKernel inst) ≤
      max 15
        (2 * vcn inst.graph.induced * (60 * (inst.b + 1) * 2 ^ (2 * vcn inst.graph.induced))) :=
  (vcKernel_bounds inst).2.1

/-- Explicit kernel-size bound `g(k)` for `vcKernel` parameterized by `vcBendParam`. -/
@[expose] def vcKernelSizeBound (k : ℕ) : ℕ :=
  let Nmax := max 6 (60 * (k + 1) * 2 ^ (2 * k))
  let Emax := max 15 (2 * k * (60 * (k + 1) * 2 ^ (2 * k)))
  100 * (Nmax + Emax + 1) ^ 2 + 2000

/-- `vcKernel` is a polynomial-time kernelization of `BRAC` parameterized by `vcn(G) + b`. -/
theorem vcKernel_isKernelization :
    IsKernelization encBRAC vcBendParam BRAC vcKernel vcKernelSizeBound where
  polyTime := vcKernel_polyTime
  mem_iff := vcKernel_mem_iff
  length_le := fun inst => by
    have hb := (vcKernel_bounds inst).2.2
    set k := vcBendParam inst
    have hvc : vcn inst.graph.induced ≤ k := Nat.le_add_right _ _
    have hbi : inst.b ≤ k := Nat.le_add_left _ _
    have hpow : 2 ^ (2 * vcn inst.graph.induced) ≤ 2 ^ (2 * k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hN_mono : max 6 (60 * (inst.b + 1) * 2 ^ (2 * vcn inst.graph.induced)) ≤
        max 6 (60 * (k + 1) * 2 ^ (2 * k)) :=
      max_le_max_left 6 (Nat.mul_le_mul (Nat.mul_le_mul_left 60 (by omega)) hpow)
    have hE_mono : max 15 (2 * vcn inst.graph.induced *
          (60 * (inst.b + 1) * 2 ^ (2 * vcn inst.graph.induced))) ≤
        max 15 (2 * k * (60 * (k + 1) * 2 ^ (2 * k))) :=
      max_le_max_left 15 (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 60 (by omega)) hpow))
    unfold vcKernelSizeBound
    exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 100
      (Nat.pow_le_pow_left (by omega) 2)) 2000)
  parameter_le := fun inst => by
    have hV := (vcKernel_bounds inst).1
    have hE := (vcKernel_bounds inst).2.1
    have hvc_le : vcn (vcKernel inst).graph.induced ≤
        Fintype.card {v // v ∈ (vcKernel inst).graph.vertices} :=
      vcn_le_card_vertices _
    have hb_le : (vcKernel inst).b ≤ 3 * numEdges (vcKernel inst) := by
      unfold vcKernel
      exact vcTrimInstance_b_le inst (approxVC inst.graph)
    set k := vcBendParam inst
    have hvc : vcn inst.graph.induced ≤ k := Nat.le_add_right _ _
    have hbi : inst.b ≤ k := Nat.le_add_left _ _
    have hpow : 2 ^ (2 * vcn inst.graph.induced) ≤ 2 ^ (2 * k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hN_mono : max 6 (60 * (inst.b + 1) * 2 ^ (2 * vcn inst.graph.induced)) ≤
        max 6 (60 * (k + 1) * 2 ^ (2 * k)) :=
      max_le_max_left 6 (Nat.mul_le_mul (Nat.mul_le_mul_left 60 (by omega)) hpow)
    have hE_mono : max 15 (2 * vcn inst.graph.induced *
          (60 * (inst.b + 1) * 2 ^ (2 * vcn inst.graph.induced))) ≤
        max 15 (2 * k * (60 * (k + 1) * 2 ^ (2 * k))) :=
      max_le_max_left 15 (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 60 (by omega)) hpow))
    rw [vcBendParam_eq]
    unfold vcKernelSizeBound
    dsimp only
    set Nmax := max 6 (60 * (k + 1) * 2 ^ (2 * k))
    set Emax := max 15 (2 * k * (60 * (k + 1) * 2 ^ (2 * k)))
    have hsq : Nmax + 3 * Emax ≤ 100 * (Nmax + Emax + 1) ^ 2 + 2000 := by nlinarith
    omega

/-- `BRAC` admits a kernel parameterized by `vcn(G) + b`. -/
theorem brac_hasKernel_vc : HasKernel encBRAC vcBendParam BRAC :=
  ⟨vcKernel, vcKernelSizeBound, vcKernel_isKernelization⟩

/-- `BRAC` belongs to `FPT` parameterized by `vcn(G) + b`. -/
theorem brac_mem_FPT_vc : BRAC ∈ FPT encBRAC vcBendParam := by
  obtain ⟨_, hDTIME⟩ := brac_mem_DTIME
  exact brac_hasKernel_vc.mem_FPT hDTIME

private theorem decidableInTimeO_of_bracKernel_vc {k : BRACInstance → BRACInstance}
    (hk_pt : ComputableInPolyTime k encBRAC encBRAC)
    (hk_iff : ∀ inst, k inst ∈ BRAC ↔ inst ∈ BRAC) :
    ∃ C₀ d : ℕ, 1 ≤ C₀ ∧
      DecidableInTimeO BRAC encBRAC fun inst =>
        (2 : ℝ) ^ (C₀ * bracPadExp (k inst)) + ((encBRAC inst).length + 1 : ℝ) ^ d :=
  decidableInTimeO_of_polyTime_with_expPad
    (decideBRACPadded_computableInPolyTime.comp
      ((hk_pt.comp (ComputableInPolyTime.fst encBRAC encBits)).prod
        (ComputableInPolyTime.snd encBRAC encBits)))
    (bracPadExp_polyTime hk_pt) fun inst => by
      dsimp only [Function.comp_apply]
      rw [← hk_iff inst]
      exact (decideBRACPadded_eq_true_iff (k inst)
        (expPad (bracPadExp (k inst))) (by rw [expPad_length])).symm

private theorem vc_exp_bound (vc b m C₀ : ℕ)
    (hm : m ≤ max 15 (2 * vc * (60 * (b + 1) * 2 ^ (2 * vc)))) :
    C₀ * (1020 * (max 1 m) ^ 2 + 10) ≤
      (2 : ℕ) ^ ((30 + Nat.size (1030 * C₀)) * (vc + Nat.log2 (b + 2) + 1)) := by
  set C := 30 + Nat.size (1030 * C₀)
  set L := vc + Nat.log2 (b + 2) + 1
  have hL1 : 1 ≤ L := by omega
  have hb_pow : b + 1 ≤ 2 ^ (Nat.log2 (b + 2) + 1) := by
    have hlt : b + 2 < 2 ^ (Nat.log2 (b + 2) + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    omega
  have hvc_pow : 2 * vc ≤ 2 ^ (2 * vc) := (Nat.lt_two_pow_self (n := 2 * vc)).le
  have hE_pow : max 1 m ≤ 2 ^ (4 * vc + Nat.log2 (b + 2) + 10) := by
    have h1 : 1 ≤ 2 ^ (4 * vc + Nat.log2 (b + 2) + 10) := Nat.one_le_pow _ _ (by decide)
    have h15 : 15 ≤ 2 ^ (4 * vc + Nat.log2 (b + 2) + 10) :=
      (by decide : 15 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hmain : 2 * vc * (60 * (b + 1) * 2 ^ (2 * vc)) ≤
        2 ^ (4 * vc + Nat.log2 (b + 2) + 10) := by
      have h60 : 60 ≤ 2 ^ 6 := by decide
      calc 2 * vc * (60 * (b + 1) * 2 ^ (2 * vc))
          ≤ 2 ^ (2 * vc) * (2 ^ 6 * 2 ^ (Nat.log2 (b + 2) + 1) * 2 ^ (2 * vc)) :=
            Nat.mul_le_mul hvc_pow (Nat.mul_le_mul (Nat.mul_le_mul h60 hb_pow) le_rfl)
        _ = 2 ^ (4 * vc + Nat.log2 (b + 2) + 7) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (4 * vc + Nat.log2 (b + 2) + 10) :=
            Nat.pow_le_pow_right (by decide) (by omega)
    exact max_le h1 (hm.trans (max_le h15 hmain))
  have hC0_pow : 1030 * C₀ ≤ 2 ^ (Nat.size (1030 * C₀)) := (Nat.lt_size_self _).le
  have h1 : 1 ≤ (max 1 m) ^ 2 :=
    Nat.one_le_pow 2 _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have h2 : C₀ * (1020 * (max 1 m) ^ 2 + 10) ≤ (1030 * C₀) * (max 1 m) ^ 2 := by nlinarith
  have h3 : (max 1 m) ^ 2 ≤ 2 ^ (8 * vc + 2 * Nat.log2 (b + 2) + 20) := by
    calc (max 1 m) ^ 2 ≤ (2 ^ (4 * vc + Nat.log2 (b + 2) + 10)) ^ 2 := Nat.pow_le_pow_left hE_pow 2
      _ = 2 ^ (8 * vc + 2 * Nat.log2 (b + 2) + 20) := by rw [← pow_mul]; congr 1; ring
  calc C₀ * (1020 * (max 1 m) ^ 2 + 10)
      ≤ (1030 * C₀) * (max 1 m) ^ 2 := h2
    _ ≤ 2 ^ (Nat.size (1030 * C₀)) * 2 ^ (8 * vc + 2 * Nat.log2 (b + 2) + 20) :=
        Nat.mul_le_mul hC0_pow h3
    _ = 2 ^ (Nat.size (1030 * C₀) + (8 * vc + 2 * Nat.log2 (b + 2) + 20)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (C * L) := Nat.pow_le_pow_right (by decide) (by dsimp only [C, L]; nlinarith)

private theorem bracPadExp_eq_vc (x : BRACInstance) :
    bracPadExp x = 1020 * (max 1 (numEdges x)) ^ 2 + 10 := rfl

/-- **Corollary 2 (`main.tex:735`)**: `BRAC` is fixed-parameter tractable parameterized by
`b + vc(G)`, and in particular decidable on multi-tape Turing machines in time
`2 ^ (2 ^ O(vc(G) + log b)) + poly(|enc|)`. -/
theorem brac_decidableInTimeO_vc :
    ∃ (C d : ℕ), 1 ≤ C ∧
      DecidableInTimeO BRAC encBRAC fun inst =>
        (2 : ℝ) ^ ((2 : ℕ) ^ (C * (vcn inst.graph.induced + Nat.log2 (inst.b + 2) + 1))) +
          ((encBRAC inst).length + 1 : ℝ) ^ d := by
  obtain ⟨C₀, d, _, hdec⟩ :=
    decidableInTimeO_of_bracKernel_vc vcKernel_polyTime vcKernel_mem_iff
  refine ⟨30 + Nat.size (1030 * C₀), d, by omega,
    hdec.mono 1 (fun inst => ?_) (fun _ => by positivity)⟩
  have hpow : (2 : ℝ) ^ (C₀ * bracPadExp (vcKernel inst)) ≤
      (2 : ℝ) ^ ((2 : ℕ) ^
        ((30 + Nat.size (1030 * C₀)) *
          (vcn inst.graph.induced + Nat.log2 (inst.b + 2) + 1))) := by
    rw [bracPadExp_eq_vc]
    exact pow_le_pow_right₀ (by norm_num)
      (vc_exp_bound (vcn inst.graph.induced) inst.b (numEdges (vcKernel inst)) C₀
        (numEdges_vcKernel_le inst))
  simp only [Nat.cast_one, one_mul]
  linarith


end Papers.arxiv_2308_10600
