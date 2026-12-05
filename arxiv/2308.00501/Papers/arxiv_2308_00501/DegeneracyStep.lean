module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.DegeneracyCore
public import Papers.arxiv_2308_00501.VertexCoverCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Step Machine: Branching Recursion and Flat Step Function

This module proves **Theorem 8 (`\label{thm:fpt-for-dk}`)**: \textsc{BFVD} can be decided in
$O^*(2^{O(d(k+1)^2)})$ time (hence $O^*(2^{O(dk^2)})$ for $k \ge 1$), establishing
fixed-parameter tractability with respect to `graphDegeneracy x.graph + x.k`.

## Main definitions

* `Papers.«arxiv-2308.00501».dkBranchApply`, `dkFollow`: pure branching recursion using
  `findBranchSetX`, `dkBranchSet`, `restrictToVC`, and `vcSolve`.
* `Papers.«arxiv-2308.00501».DKState`, `dkStep`: flat single-loop polynomial-time step
  machine executing the depth-`k` branching tree and vertex-cover leaves.

## Main results

* `Papers.«arxiv-2308.00501».vcStep_ge_eq_vcSolve`: over-iterating `vcStep` beyond its exact
  horizon agrees identically with `vcSolve`.
* `Papers.«arxiv-2308.00501».dkFollow_spec`: soundness and completeness of the branching tree.
* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_dk`: **Theorem 8 (`\label{thm:fpt-for-dk}`)**.
* `Papers.«arxiv-2308.00501».bfvd_mem_FPT_dk`: `BFVD ∈ FPT encBFVD (fun x => graphDegeneracy + k)`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Over-iterating `vcStep` beyond its exact horizon -/

/-- Iterating `vcStep` for any `t ≥ (1 + |X| + 2^|X|)^k * 2^|X|` ticks (when `k < |X|`) produces
the exact same boolean answer as `vcSolve G X i j k`. -/
theorem vcStep_ge_eq_vcSolve {G : Graph} {X : List ℕ} {i j k t : ℕ}
    (hXk : k < X.length)
    (ht : (1 + X.length + 2 ^ X.length) ^ k * 2 ^ X.length ≤ t) :
    ((vcStep G X i j (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[t]
      (List.replicate k 0, 0, true, false)).2.2.2 = vcSolve G X i j k := by
  rw [vcSolve_of_lt G X i j k hXk]
  set lim := 2 ^ X.length
  set base := 1 + X.length + lim
  have hlim : 0 < lim := Nat.two_pow_pos X.length
  have hbase : 1 ≤ base := by omega
  apply Bool.eq_iff_iff.mpr
  rw [(vcStep_spec G X i j base lim k hlim t).2.2.2,
    (vcStep_spec G X i j base lim k hlim (base ^ k * lim)).2.2.2,
    Nat.mul_div_cancel _ hlim]
  constructor
  · rintro ⟨q, _, hok⟩
    set digits := (nextOdometer base)^[q] (List.replicate k 0)
    have hlen : digits.length = k := by
      simpa [digits] using length_iterate_nextOdometer base q (List.replicate k 0)
    have hlt : ∀ c ∈ digits, c < base :=
      iterate_nextOdometer_lt hbase q fun c hc => by
        rw [(List.mem_replicate.mp hc).2]; omega
    obtain ⟨hq_lt, hq_eq⟩ := exists_iter_nextOdometer hbase hlen hlt
    exact ⟨odomVal base digits, hq_lt, hq_eq.symm ▸ hok⟩
  · rintro ⟨q, hq, hok⟩
    have hle : base ^ k ≤ t / lim := by
      calc base ^ k = base ^ k * lim / lim := (Nat.mul_div_cancel _ hlim).symm
        _ ≤ t / lim := Nat.div_le_div_right ht
    exact ⟨q, hq.trans_le hle, hok⟩

/-! ### Pure branching recursion for Section 3 -/

/-- One branching step of the Section 3 algorithm: if `findBranchSetX (G - D) i j thresh` has
length `< thresh`, keep `D` unchanged; otherwise prepend the `c`-th vertex of
`W = dkBranchSet (G - D) X k` (if in bounds) to `D`. -/
def dkBranchApply (G : Graph) (i j k thresh : ℕ) (D : List ℕ) (c : ℕ) : List ℕ :=
  let curG := deleteVerts G D
  let X := findBranchSetX curG i j thresh
  if X.length < thresh then D
  else
    let W := dkBranchSet curG X k
    if c < W.length then W.getD c 0 :: D else D

/-- Evaluate a length-`k` branch choice list `digits`: apply `dkBranchApply` along `digits` to
obtain `D`, then check `|X| < thresh` and solve the bounded-vertex-cover core `restrictToVC curG X`
with remaining budget `k - D.length`. -/
def dkFollow (G : Graph) (i j k thresh : ℕ) (digits : List ℕ) : Bool :=
  let D := digits.foldl (dkBranchApply G i j k thresh) []
  let curG := deleteVerts G D
  let X := findBranchSetX curG i j thresh
  if X.length < thresh then
    vcSolve (restrictToVC curG X) X i j (k - D.length)
  else false

/-- `dkBranchApply` maintains duplicate-freeness, membership in `G.vertices`, and size
`≤ acc.length + cs.length`. -/
theorem dkBranchApply_foldl_inv {G : Graph} {i j k thresh : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (cs acc : List ℕ) (hnd : acc.Nodup) (hmem : ∀ v ∈ acc, v ∈ G.vertices) :
    let res := cs.foldl (dkBranchApply G i j k thresh) acc
    res.Nodup ∧ (∀ v ∈ res, v ∈ G.vertices) ∧ res.length ≤ acc.length + cs.length := by
  induction cs generalizing acc with
  | nil => exact ⟨hnd, hmem, by simp⟩
  | cons c cs ih =>
    dsimp only [List.foldl_cons]
    have hstep : (dkBranchApply G i j k thresh acc c).Nodup ∧
        (∀ v ∈ dkBranchApply G i j k thresh acc c, v ∈ G.vertices) ∧
        (dkBranchApply G i j k thresh acc c).length ≤ acc.length + 1 := by
      unfold dkBranchApply
      dsimp only
      split_ifs with hlt hc
      · exact ⟨hnd, hmem, Nat.le_succ _⟩
      · set curG := deleteVerts G acc
        set X := findBranchSetX curG i j thresh
        set W := dkBranchSet curG X k
        have hwW : W.getD c 0 ∈ W := by
          rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
        have hXmem : ∀ v ∈ X, v ∈ curG.vertices :=
          (findBranchSetX_spec (G := curG) (i := i) (j := j) (threshold := thresh) hi hj).2.1
        have hwCur : W.getD c 0 ∈ curG.vertices := by
          rcases mem_dkBranchSet_iff.mp hwW with h | h
          · exact hXmem _ h
          · exact (heavyNeighbors_basic curG X k).2 _ h
        obtain ⟨hwG, hwNot⟩ := mem_deleteVerts_vertices.mp hwCur
        refine ⟨List.nodup_cons.mpr ⟨hwNot, hnd⟩, fun v hv => ?_, by simp⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hwG
        · exact hmem v hv'
      · exact ⟨hnd, hmem, Nat.le_succ _⟩
    obtain ⟨h1, h2, h3⟩ := ih _ hstep.1 hstep.2.1
    exact ⟨h1, h2, by simp only [List.length_cons]; omega⟩

/-- Helper: adding a deleted prefix `D` back to a solution of `deleteVerts G D` yields a solution
of `G`. -/
private theorem hasBFVDSolution_of_deleteVerts {G : Graph} {i j k : ℕ} {D : List ℕ}
    (hDnd : D.Nodup) (hDmem : ∀ v ∈ D, v ∈ G.vertices) (hDlen : D.length ≤ k)
    (hsub : HasBFVDSolution (deleteVerts G D).induced i j (k - D.length)) :
    HasBFVDSolution G.induced i j k := by
  rw [hasBFVDSolution_induced_iff_exists_list] at hsub ⊢
  obtain ⟨D', hD'nd, hD'mem, hD'len, hD'free⟩ := hsub
  have hdisj : ∀ a ∈ D', ∀ b ∈ D, a ≠ b := fun a ha b hb heq =>
    (mem_deleteVerts_vertices.mp (hD'mem a ha)).2 (heq ▸ hb)
  refine ⟨D' ++ D, List.nodup_append.mpr ⟨hD'nd, hDnd, hdisj⟩, fun v hv => ?_,
    by rw [List.length_append]; omega, ?_⟩
  · rcases List.mem_append.mp hv with h | h
    · exact (mem_deleteVerts_vertices.mp (hD'mem v h)).1
    · exact hDmem v h
  · have hiso : (deleteVerts G (D' ++ D)).induced ≃g (deleteVerts (deleteVerts G D) D').induced :=
      { toFun := fun v => ⟨v.1, by
          obtain ⟨hvG, hvNot⟩ := mem_deleteVerts_vertices.mp v.2
          rw [mem_deleteVerts_vertices, mem_deleteVerts_vertices]
          exact ⟨⟨hvG, fun h => hvNot (List.mem_append_right D' h)⟩,
            fun h => hvNot (List.mem_append_left D h)⟩⟩
        invFun := fun v => ⟨v.1, by
          obtain ⟨hv1, hvNotD'⟩ := mem_deleteVerts_vertices.mp v.2
          obtain ⟨hvG, hvNotD⟩ := mem_deleteVerts_vertices.mp hv1
          rw [mem_deleteVerts_vertices]
          refine ⟨hvG, fun h => ?_⟩
          rcases List.mem_append.mp h with h1 | h2
          · exact hvNotD' h1
          · exact hvNotD h2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro a b
          simp only [deleteVerts_induced_adj_iff]
          rfl }
    exact (isBicliqueFree_iso_iff hiso).mpr hD'free

/-- Helper: given a solution list `Dstar` of `G` containing a duplicate-free prefix `D`, the
remaining vertices `Dstar.filter (· ∉ D)` form a BFVD solution of `deleteVerts G D` of size
`Dstar.length - D.length`. -/
private theorem deleteVerts_isBFVDSolution_rem {G : Graph} {i j k : ℕ}
    {Dstar D : List ℕ} (hSnd : Dstar.Nodup) (hSmem : ∀ v ∈ Dstar, v ∈ G.vertices)
    (hSlen : Dstar.length ≤ k) (hSfree : IsBicliqueFree (deleteVerts G Dstar).induced i j)
    (hDnd : D.Nodup) (hDsub : ∀ v ∈ D, v ∈ Dstar) :
    let curG := deleteVerts G D
    let Drem := Dstar.filter (fun v => !D.any (· == v))
    let Vrem : Finset { u // u ∈ curG.vertices } := Finset.univ.filter (fun u => u.1 ∈ Drem)
    Drem.Nodup ∧ (∀ v ∈ Drem, v ∈ curG.vertices) ∧ Drem.length + D.length = Dstar.length ∧
    IsBFVDSolution curG.induced i j (k - D.length) Vrem := by
  classical
  set curG := deleteVerts G D
  set Drem := Dstar.filter (fun v => !D.any (· == v))
  set Vrem : Finset { u // u ∈ curG.vertices } := Finset.univ.filter (fun u => u.1 ∈ Drem)
  have hRnd : Drem.Nodup := hSnd.filter _
  have hRmem : ∀ v ∈ Drem, v ∈ curG.vertices := fun v hv => by
    obtain ⟨hvS, hvNot⟩ := List.mem_filter.mp hv
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hvNot
    exact mem_deleteVerts_vertices.mpr ⟨hSmem v hvS, fun h => hvNot v h rfl⟩
  have hpart := List.length_eq_length_filter_add (fun v => D.any (· == v)) (l := Dstar)
  have hfiltD : (Dstar.filter (fun v => D.any (· == v))).length = D.length := by
    have heq : (Dstar.filter (fun v => D.any (· == v))).toFinset = D.toFinset := by
      ext v
      simp only [List.mem_toFinset, List.mem_filter, List.any_eq_true, beq_iff_eq]
      exact ⟨fun ⟨_, w, hw, h⟩ => h ▸ hw, fun hv => ⟨hDsub v hv, v, hv, rfl⟩⟩
    rw [← List.toFinset_card_of_nodup (hSnd.filter _), heq, List.toFinset_card_of_nodup hDnd]
  have hRlen : Drem.length + D.length = Dstar.length := by
    dsimp only [Drem]
    omega
  have hVcard : Vrem.card = Drem.length := by
    have himg : Vrem.image Subtype.val = Drem.toFinset := by
      ext v
      simp only [Vrem, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hv => ⟨⟨v, hRmem v hv⟩, hv, rfl⟩⟩
    rw [← List.toFinset_card_of_nodup hRnd, ← himg,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hiso : curG.induced.induce (Vrem : Set { u // u ∈ curG.vertices })ᶜ ≃g
      (deleteVerts G Dstar).induced :=
    { toFun := fun v => ⟨v.1.1, by
        obtain ⟨hvG, hvNotD⟩ := mem_deleteVerts_vertices.mp v.1.2
        have hvNotR : v.1.1 ∉ Drem := fun h =>
          v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        refine mem_deleteVerts_vertices.mpr ⟨hvG, fun hvS => hvNotR ?_⟩
        refine List.mem_filter.mpr ⟨hvS, ?_⟩
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
        intro w hw hwv; exact hvNotD (hwv ▸ hw)⟩
      invFun := fun v => ⟨⟨v.1, by
        obtain ⟨hvG, hvNotS⟩ := mem_deleteVerts_vertices.mp v.2
        exact mem_deleteVerts_vertices.mpr ⟨hvG, fun h => hvNotS (hDsub v.1 h)⟩⟩, by
        intro hmem
        have hvR : v.1 ∈ Drem := (Finset.mem_filter.mp hmem).2
        exact (mem_deleteVerts_vertices.mp v.2).2 (List.mem_filter.mp hvR).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro a b
        change (deleteVerts G Dstar).induced.Adj ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ ↔
          curG.induced.Adj a.1 b.1
        simp only [curG, deleteVerts_induced_adj_iff] }
  refine ⟨hRnd, hRmem, hRlen, isBFVDSolution_iff.mpr ⟨?_, ?_⟩⟩
  · change Vrem.card ≤ k - D.length; omega
  · exact (isBicliqueFree_iso_iff hiso).mpr hSfree

/-- Exact soundness and completeness of `dkFollow` for any degeneracy bound `d ≥ graphDegeneracy G`
and `1 ≤ i ≤ j`. -/
theorem dkFollow_spec {G : Graph} {i j d k : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hd : graphDegeneracy G ≤ d) :
    (∃ digits : List ℕ, digits.length = k ∧
      (∀ c ∈ digits, c < (8 * d + 4) * k + i) ∧
      dkFollow G i j k (max 1 ((4 * d + 2) * k)) digits = true) ↔
    HasBFVDSolution G.induced i j k := by
  have hj : 1 ≤ j := hi.trans hij
  set thresh := max 1 ((4 * d + 2) * k)
  set B := (8 * d + 4) * k + i
  constructor
  · rintro ⟨digits, hlen, _, hok⟩
    dsimp only [dkFollow] at hok
    set D := digits.foldl (dkBranchApply G i j k thresh) []
    set curG := deleteVerts G D
    set X := findBranchSetX curG i j thresh
    obtain ⟨hDnd, hDmem, hDlen⟩ :=
      dkBranchApply_foldl_inv hi hj digits [] List.nodup_nil (fun _ h => by cases h)
    have hDlen' : D.length ≤ k := by simpa [hlen] using hDlen
    by_cases hXlt : X.length < thresh
    · simp only [hXlt, ↓reduceIte] at hok
      obtain ⟨hXnd, hXmem, _, _, hfull⟩ :=
        findBranchSetX_spec (G := curG) (i := i) (j := j) (threshold := thresh) hi hj
      have hss_sub : ∀ v : { u // u ∈ curG.vertices },
          v ∈ smallerSideUnion curG.induced i j → v.1 ∈ X := fun v hv => (hfull hXlt v).mp hv
      have hXvc := isVertexCover_restrictToVC curG X
      have hXmem_r : ∀ v ∈ X, v ∈ (restrictToVC curG X).vertices := fun v hv =>
        mem_restrictToVC_vertices.mpr (hXmem v hv)
      have hsol_r : HasBFVDSolution (restrictToVC curG X).induced i j (k - D.length) :=
        (vcSolve_eq_true_iff hXnd hXmem_r hXvc hi hij).mp hok
      have hsol_cur : HasBFVDSolution curG.induced i j (k - D.length) :=
        (hasBFVDSolution_restrictToVC_iff hss_sub).mp hsol_r
      exact hasBFVDSolution_of_deleteVerts hDnd hDmem hDlen' hsol_cur
    · simp only [hXlt, ↓reduceIte] at hok
      cases hok
  · intro hsol
    rw [hasBFVDSolution_induced_iff_exists_list] at hsol
    obtain ⟨Dstar, hSnd, hSmem, hSlen, hSfree⟩ := hsol
    have hbranch : ∀ (m : ℕ) (D : List ℕ), D.Nodup → (∀ v ∈ D, v ∈ Dstar) → D.length + m = k →
        ∃ ds : List ℕ, ds.length = m ∧ (∀ c ∈ ds, c < B) ∧
          let D' := ds.foldl (dkBranchApply G i j k thresh) D
          D'.Nodup ∧ (∀ v ∈ D', v ∈ Dstar) ∧ D'.length ≤ k ∧
          (findBranchSetX (deleteVerts G D') i j thresh).length < thresh := by
      intro m
      induction m with
      | zero =>
        intro D hDnd hDsub hDlen
        refine ⟨[], rfl, (fun _ h => by cases h), hDnd, hDsub, by simp; omega, ?_⟩
        simp only [List.foldl_nil]
        obtain ⟨_, _, hRlen, hVsol⟩ :=
          deleteVerts_isBFVDSolution_rem hSnd hSmem hSlen hSfree hDnd hDsub
        have hVempty : (Finset.univ.filter
            (fun u : { w // w ∈ (deleteVerts G D).vertices } =>
              u.1 ∈ Dstar.filter (fun v => !D.any (· == v)))) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have h0 : (Dstar.filter (fun v => !D.any (· == v))).length = 0 := by omega
          rw [List.length_eq_zero_iff.mp h0]
          simp
        have hfree_cur : IsBicliqueFree (deleteVerts G D).induced i j := by
          have hf := (isBFVDSolution_iff.mp hVsol).2
          rw [hVempty] at hf
          have hiso : (deleteVerts G D).induced ≃g
              (deleteVerts G D).induced.induce
                ((∅ : Finset { u // u ∈ (deleteVerts G D).vertices }) : Set _)ᶜ :=
            { toFun := fun v => ⟨v, by simp⟩
              invFun := fun v => v.1
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          exact (isBicliqueFree_iso_iff hiso).mpr hf
        have hXnil : findBranchSetX (deleteVerts G D) i j thresh = [] := by
          obtain ⟨_, hXmem, _, ⟨𝒳, h𝒳sub, h𝒳eq⟩, _⟩ :=
            findBranchSetX_spec (G := deleteVerts G D) (i := i) (j := j)
              (threshold := thresh) hi hj
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro v hv
          obtain ⟨S, hS𝒳, hvS⟩ := (h𝒳eq ⟨v, hXmem v hv⟩).mp hv
          obtain ⟨T, hST⟩ := mem_smallerSides_iff.mp (h𝒳sub hS𝒳)
          exact (isBicliqueFree_iff.mp hfree_cur) (hasBiclique_iff.mpr ⟨S, T, hST⟩)
        rw [hXnil]
        simp only [List.length_nil]
        omega
      | succ m ih =>
        intro D hDnd hDsub hDlen
        set curG := deleteVerts G D
        set X := findBranchSetX curG i j thresh
        by_cases hXlt : X.length < thresh
        · have hrep : ∀ n, (List.replicate n 0).foldl (dkBranchApply G i j k thresh) D = D := by
            intro n; induction n with
            | zero => rfl
            | succ n ihn =>
              rw [List.replicate_succ, List.foldl_cons]
              have hstep0 : dkBranchApply G i j k thresh D 0 = D := by
                simp only [dkBranchApply, curG, X, hXlt, ↓reduceIte]
              rw [hstep0, ihn]
          refine ⟨List.replicate (m + 1) 0, List.length_replicate, fun c hc => ?_, ?_⟩
          · rw [(List.mem_replicate.mp hc).2]; omega
          · rw [hrep (m + 1)]
            exact ⟨hDnd, hDsub, by omega, hXlt⟩
        · have hk1 : 1 ≤ k := by omega
          have hthresh_eq : thresh = (4 * d + 2) * k := by
            have : 1 ≤ (4 * d + 2) * k := by nlinarith
            exact Nat.max_eq_right this
          have hXge : (4 * d + 2) * k ≤ (findBranchSetX curG i j ((4 * d + 2) * k)).length := by
            rw [← hthresh_eq]; exact Nat.le_of_not_lt hXlt
          have hd_cur : graphDegeneracy curG ≤ d := (graphDegeneracy_deleteVerts_le G D).trans hd
          obtain ⟨hW_nd, hW_mem, hW_len, hW_hit⟩ :=
            lemma_branches_of_X_large (G := curG) (i := i) (j := j) (d := d) (k := k)
              hi hij hk1 hd_cur hXge
          obtain ⟨_, _, _, hVsol⟩ :=
            deleteVerts_isBFVDSolution_rem hSnd hSmem hSlen hSfree hDnd hDsub
          have hVsol_k : IsBFVDSolution curG.induced i j k
              (Finset.univ.filter (fun u : { w // w ∈ curG.vertices } =>
                u.1 ∈ Dstar.filter (fun v => !D.any (· == v)))) := by
            obtain ⟨hcard, hfree⟩ := isBFVDSolution_iff.mp hVsol
            exact isBFVDSolution_iff.mpr ⟨hcard.trans (Nat.sub_le k D.length), hfree⟩
          obtain ⟨v, hvV, hvW⟩ := hW_hit _ hVsol_k
          have hvR : v.1 ∈ Dstar.filter (fun u => !D.any (· == u)) := (Finset.mem_filter.mp hvV).2
          have hvS : v.1 ∈ Dstar := (List.mem_filter.mp hvR).1
          have hvNotD : v.1 ∉ D := (mem_deleteVerts_vertices.mp v.2).2
          set W := dkBranchSet curG X k
          have hvW' : v.1 ∈ W := by simpa [W, X, hthresh_eq] using hvW
          obtain ⟨c, hc_lt, hc_eq⟩ := List.getElem_of_mem hvW'
          have hW_len' : W.length ≤ B := by simpa [W, X, B, hthresh_eq] using hW_len
          have hstep_c : dkBranchApply G i j k thresh D c = v.1 :: D := by
            unfold dkBranchApply
            change (if X.length < thresh then D else
              if c < W.length then W.getD c 0 :: D else D) = v.1 :: D
            simp only [hXlt, hc_lt, ↓reduceIte, List.getD_eq_getElem _ _ hc_lt, hc_eq]
          obtain ⟨ds', hds'_len, hds'_lt, hres⟩ := ih (v.1 :: D)
            (List.nodup_cons.mpr ⟨hvNotD, hDnd⟩)
            (fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hvS
              · exact hDsub u hu')
            (by simp only [List.length_cons]; omega)
          refine ⟨c :: ds', by simp [hds'_len], fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hc_lt.trans_le hW_len'
            · exact hds'_lt x hx'
          · simpa only [List.foldl_cons, hstep_c] using hres
    obtain ⟨digits, hlen, hlt, hDnd, hDsub, hDlen, hXlt⟩ :=
      hbranch k [] List.nodup_nil (fun _ h => by cases h) (by simp)
    refine ⟨digits, hlen, hlt, ?_⟩
    set D := digits.foldl (dkBranchApply G i j k thresh) []
    set curG := deleteVerts G D
    set X := findBranchSetX curG i j thresh
    unfold dkFollow
    change (if X.length < thresh then vcSolve (restrictToVC curG X) X i j (k - D.length) else false)
      = true
    simp only [hXlt, ↓reduceIte]
    obtain ⟨hXnd, hXmem, _, _, hfull⟩ :=
      findBranchSetX_spec (G := curG) (i := i) (j := j) (threshold := thresh) hi hj
    have hss_sub : ∀ v : { u // u ∈ curG.vertices },
        v ∈ smallerSideUnion curG.induced i j → v.1 ∈ X := fun v hv => (hfull hXlt v).mp hv
    have hXvc := isVertexCover_restrictToVC curG X
    have hXmem_r : ∀ v ∈ X, v ∈ (restrictToVC curG X).vertices := fun v hv =>
      mem_restrictToVC_vertices.mpr (hXmem v hv)
    obtain ⟨_, _, _, hVsol⟩ := deleteVerts_isBFVDSolution_rem hSnd hSmem hSlen hSfree hDnd hDsub
    have hsol_cur : HasBFVDSolution curG.induced i j (k - D.length) :=
      hasBFVDSolution_iff.mpr ⟨_, hVsol⟩
    have hsol_r : HasBFVDSolution (restrictToVC curG X).induced i j (k - D.length) :=
      (hasBFVDSolution_restrictToVC_iff hss_sub).mpr hsol_cur
    exact (vcSolve_eq_true_iff hXnd hXmem_r hXvc hi hij).mpr hsol_r

/-! ### Flat single-loop step machine for Theorem 8 -/

/-- Scan sub-state `(r, mask, Xacc)` for `paddedScanStep`. -/
abbrev DKScanState := ℕ × ℕ × List ℕ

/-- Vertex-cover leaf sub-state `(vcOdom, vcMask, vcAllOk, vcFound)` for `vcStep`. -/
abbrev DKVCState := List ℕ × ℕ × Bool × Bool

/-- Full dynamic state of the Section 3 flat step machine:
`((digits, phase, D), (tick, sc), (vcX, vcSt, ans))`. -/
abbrev DKState :=
  (List ℕ × ℕ × List ℕ) × (ℕ × DKScanState) × (List ℕ × DKVCState × Bool)

/-- One polynomial-time step of the Section 3 branching + vertex-cover algorithm. -/
def dkStep (G : Graph) (i j thresh k branchBase scanLim vcLim : ℕ) (st : DKState) : DKState :=
  let digits := st.1.1
  let phase := st.1.2.1
  let D := st.1.2.2
  let tick := st.2.1.1
  let sc := st.2.1.2
  let vcX := st.2.2.1
  let vcSt := st.2.2.2.1
  let ans := st.2.2.2.2
  let curG := deleteVerts G D
  if phase ≤ k then
    let curOrd := degenOrder curG
    let curD := degenBound curG curOrd
    if tick < scanLim then
      let sc' := paddedScanStep curG curOrd curD (branchXStep i j thresh) sc
      ((digits, phase, D), (tick + 1, sc'), (vcX, vcSt, ans))
    else if phase < k then
      let X := sc.2.2
      let D' :=
        if X.length < thresh then D
        else
          let W := dkBranchSet curG X k
          let c := digits.getD phase 0
          if c < W.length then W.getD c 0 :: D else D
      ((digits, phase + 1, D'), (0, (0, 0, [])), (vcX, vcSt, ans))
    else
      let X := sc.2.2
      if X.length < thresh then
        if X.length ≤ k - D.length then
          ((digits, k + 1, D), (0, (0, 0, [])), ([], ([], 0, true, false), true))
        else
          ((digits, k + 1, D), (0, (0, 0, [])),
            (X, (List.replicate (k - D.length) 0, 0, true, false), ans))
      else
        ((digits, k + 1, D), (0, (0, 0, [])), ([], ([], 0, true, false), ans))
  else
    if tick < vcLim then
      let vcSt' :=
        if k - D.length < vcX.length then
          vcStep (restrictToVC curG vcX) vcX i j
            (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length) vcSt
        else vcSt
      ((digits, phase, D), (tick + 1, sc), (vcX, vcSt', ans))
    else
      ((nextOdometer branchBase digits, 0, []), (0, (0, 0, [])),
        ([], ([], 0, true, false), ans || vcSt.2.2.2))

/-- Running `dkStep` for `t ≤ scanLim` ticks inside any Phase A level `phase ≤ k` advances only
`tick` and `sc` via `paddedScanStep`. -/
private theorem dkStep_scan_iter (G : Graph) (i j thresh k branchBase scanLim vcLim : ℕ)
    (digits D : List ℕ) (phase : ℕ) (hph : phase ≤ k) (ans : Bool)
    {t : ℕ} (ht : t ≤ scanLim) :
    (dkStep G i j thresh k branchBase scanLim vcLim)^[t]
      ((digits, phase, D), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) =
      ((digits, phase, D),
        (t, (paddedScanStep (deleteVerts G D) (degenOrder (deleteVerts G D))
          (degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)))
          (branchXStep i j thresh))^[t] (0, 0, [])),
        ([], ([], 0, true, false), ans)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
    have hlt : t < scanLim := Nat.lt_of_succ_le ht
    unfold dkStep
    simp only [hph, hlt, ↓reduceIte]

/-- Running `dkStep` for `scanLim + 1` ticks from a Phase A level `phase < k` advances `phase`
by `1` and updates `D` via `dkBranchApply`. -/
private theorem dkStep_phaseA_one (G : Graph) (i j thresh k branchBase scanLim vcLim : ℕ)
    (digits D : List ℕ) (phase : ℕ) (hph : phase < k) (ans : Bool)
    (hscan : (degenOrder (deleteVerts G D)).length *
      2 ^ degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)) ≤ scanLim) :
    (dkStep G i j thresh k branchBase scanLim vcLim)^[scanLim + 1]
      ((digits, phase, D), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) =
      ((digits, phase + 1, dkBranchApply G i j k thresh D (digits.getD phase 0)),
        (0, (0, 0, [])), ([], ([], 0, true, false), ans)) := by
  rw [Function.iterate_succ_apply',
    dkStep_scan_iter G i j thresh k branchBase scanLim vcLim digits D phase hph.le ans le_rfl]
  have hX : ((paddedScanStep (deleteVerts G D) (degenOrder (deleteVerts G D))
      (degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)))
      (branchXStep i j thresh))^[scanLim] (0, 0, [])).2.2 =
      findBranchSetX (deleteVerts G D) i j thresh := by
    rw [paddedScanStep_eq_scanBicliques _ _ _ hscan, findBranchSetX_eq_scanBicliques]
  unfold dkStep dkBranchApply
  simp only [hph.le, lt_irrefl, hph, ↓reduceIte, hX]

/-- Running `dkStep` for `t ≤ vcLim` ticks in Phase B (`phase = k + 1`) advances only `tick` and
(when `k - D.length < vcX.length`) `vcSt` via `vcStep`. -/
private theorem dkStep_phaseB_iter (G : Graph) (i j thresh k branchBase scanLim vcLim : ℕ)
    (digits D vcX : List ℕ) (vcSt₀ : DKVCState) (ans : Bool)
    {t : ℕ} (ht : t ≤ vcLim) :
    (dkStep G i j thresh k branchBase scanLim vcLim)^[t]
      ((digits, k + 1, D), (0, (0, 0, [])), (vcX, vcSt₀, ans)) =
      ((digits, k + 1, D), (t, (0, 0, [])),
        (vcX,
          (if k - D.length < vcX.length then
            (vcStep (restrictToVC (deleteVerts G D) vcX) vcX i j
              (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length))^[t] vcSt₀
          else vcSt₀),
          ans)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
    have hlt : t < vcLim := Nat.lt_of_succ_le ht
    have hnotle : ¬ (k + 1 ≤ k) := by omega
    unfold dkStep
    simp only [hnotle, hlt, ↓reduceIte]
    split_ifs
    · rw [Function.iterate_succ_apply']
    · rfl

/-- Exact transition across ONE complete branch of `(k + 1) * (scanLim + 1) + (vcLim + 1)` ticks
(assuming `digits.length = k` and `vcLim` dominates all `|X| < thresh`, `krem ≤ k` VC horizons). -/
theorem dkStep_one_branch (G : Graph) (i j thresh k branchBase scanLim vcLim : ℕ)
    (hscan_all : ∀ D : List ℕ, (degenOrder (deleteVerts G D)).length *
      2 ^ degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)) ≤ scanLim)
    (hvc_all : ∀ m < thresh, ∀ krem ≤ k,
      (1 + m + 2 ^ m) ^ krem * 2 ^ m ≤ vcLim)
    (digits : List ℕ) (hdig_len : digits.length = k) (ans : Bool) :
    (dkStep G i j thresh k branchBase scanLim vcLim)^[(k + 1) * (scanLim + 1) + (vcLim + 1)]
      ((digits, 0, []), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) =
      ((nextOdometer branchBase digits, 0, []), (0, (0, 0, [])),
        ([], ([], 0, true, false), ans || dkFollow G i j k thresh digits)) := by
  have hphaseA : ∀ m ≤ k,
      (dkStep G i j thresh k branchBase scanLim vcLim)^[m * (scanLim + 1)]
        ((digits, 0, []), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) =
        ((digits, m, (digits.take m).foldl (dkBranchApply G i j k thresh) []),
          (0, (0, 0, [])), ([], ([], 0, true, false), ans)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih (Nat.le_of_succ_le hm)]
      rw [dkStep_phaseA_one G i j thresh k branchBase scanLim vcLim digits _ m
        (Nat.lt_of_succ_le hm) ans (hscan_all _)]
      have hlt : m < digits.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.getD_eq_getElem _ _ hlt]
  have hA_end := hphaseA k le_rfl
  rw [List.take_of_length_le hdig_len.le] at hA_end
  set D := digits.foldl (dkBranchApply G i j k thresh) []
  set curG := deleteVerts G D
  set X := findBranchSetX curG i j thresh
  rw [show (k + 1) * (scanLim + 1) + (vcLim + 1) =
      (vcLim + 1) + (scanLim + 1) + k * (scanLim + 1) by ring,
    Function.iterate_add_apply, Function.iterate_add_apply, hA_end]
  -- Phase A final level `phase = k`: `scanLim` scan steps + 1 transition step
  have hX_eq : ((paddedScanStep curG (degenOrder curG) (degenBound curG (degenOrder curG))
      (branchXStep i j thresh))^[scanLim] (0, 0, [])).2.2 = X := by
    rw [paddedScanStep_eq_scanBicliques _ _ _ (hscan_all D), ← findBranchSetX_eq_scanBicliques]
  have hmid : (dkStep G i j thresh k branchBase scanLim vcLim)^[scanLim + 1]
      ((digits, k, D), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) =
      if X.length < thresh then
        if X.length ≤ k - D.length then
          ((digits, k + 1, D), (0, (0, 0, [])), ([], ([], 0, true, false), true))
        else
          ((digits, k + 1, D), (0, (0, 0, [])),
            (X, (List.replicate (k - D.length) 0, 0, true, false), ans))
      else
        ((digits, k + 1, D), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) := by
    rw [Function.iterate_succ_apply',
      dkStep_scan_iter G i j thresh k branchBase scanLim vcLim digits D k le_rfl ans le_rfl]
    unfold dkStep
    simp only [le_rfl, lt_irrefl, ↓reduceIte, hX_eq, curG]
  rw [hmid]
  have hnotle : ¬ (k + 1 ≤ k) := by omega
  by_cases hXlt : X.length < thresh
  · simp only [hXlt, ↓reduceIte]
    by_cases hXle : X.length ≤ k - D.length
    · simp only [hXle, ↓reduceIte]
      rw [Function.iterate_succ_apply',
        dkStep_phaseB_iter G i j thresh k branchBase scanLim vcLim digits D [] _ true le_rfl]
      unfold dkStep dkFollow
      simp only [hnotle, lt_irrefl, List.length_nil, Nat.not_lt_zero, ↓reduceIte, Bool.true_or]
      congr 2; congr 1; congr 1
      change true = (ans || if X.length < thresh then
        vcSolve (restrictToVC curG X) X i j (k - D.length) else false)
      simp only [hXlt, ↓reduceIte, vcSolve_of_le _ _ _ _ _ hXle, Bool.or_true]
    · have hklt : k - D.length < X.length := Nat.lt_of_not_ge hXle
      simp only [hXle, ↓reduceIte]
      rw [Function.iterate_succ_apply',
        dkStep_phaseB_iter G i j thresh k branchBase scanLim vcLim digits D X _ ans le_rfl]
      simp only [hklt, ↓reduceIte]
      have hvc_eq := vcStep_ge_eq_vcSolve (G := restrictToVC curG X) (X := X) (i := i) (j := j)
        (k := k - D.length) (t := vcLim) hklt
        (hvc_all X.length hXlt (k - D.length) (Nat.sub_le _ _))
      unfold dkStep dkFollow
      simp only [hnotle, lt_irrefl, hXlt, ↓reduceIte, curG, X, D]
      rw [hvc_eq]
  · simp only [hXlt, ↓reduceIte]
    rw [Function.iterate_succ_apply',
      dkStep_phaseB_iter G i j thresh k branchBase scanLim vcLim digits D [] _ ans le_rfl]
    unfold dkStep dkFollow
    simp only [hnotle, lt_irrefl, List.length_nil, Nat.not_lt_zero, ↓reduceIte, Bool.or_false]
    congr 2; congr 1; congr 1
    change ans = (ans || if X.length < thresh then
      vcSolve (restrictToVC curG X) X i j (k - D.length) else false)
    simp only [hXlt, ↓reduceIte, Bool.or_false]

/-- Exact state after `q` full branches of `dkStep`. -/
theorem dkStep_branches_iter (G : Graph) (i j thresh k branchBase scanLim vcLim : ℕ)
    (hscan_all : ∀ D : List ℕ, (degenOrder (deleteVerts G D)).length *
      2 ^ degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)) ≤ scanLim)
    (hvc_all : ∀ m < thresh, ∀ krem ≤ k,
      (1 + m + 2 ^ m) ^ krem * 2 ^ m ≤ vcLim)
    (q : ℕ) :
    ∃ ans : Bool,
      (dkStep G i j thresh k branchBase scanLim vcLim)^[q * ((k + 1) * (scanLim + 1) + (vcLim + 1))]
        ((List.replicate k 0, 0, []), (0, (0, 0, [])), ([], ([], 0, true, false), false)) =
        (((nextOdometer branchBase)^[q] (List.replicate k 0), 0, []),
          (0, (0, 0, [])), ([], ([], 0, true, false), ans)) ∧
      (ans = true ↔ ∃ q' < q,
        dkFollow G i j k thresh ((nextOdometer branchBase)^[q'] (List.replicate k 0)) = true) := by
  induction q with
  | zero =>
    refine ⟨false, by simp, ?_⟩
    simp
  | succ q ih =>
    obtain ⟨ans, hst, hans⟩ := ih
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, hst]
    have hlen : ((nextOdometer branchBase)^[q] (List.replicate k 0)).length = k := by
      simpa using length_iterate_nextOdometer branchBase q (List.replicate k 0)
    rw [dkStep_one_branch G i j thresh k branchBase scanLim vcLim hscan_all hvc_all _ hlen ans]
    refine ⟨ans || dkFollow G i j k thresh ((nextOdometer branchBase)^[q] (List.replicate k 0)),
      by rw [Function.iterate_succ_apply'], ?_⟩
    rw [Bool.or_eq_true, hans]
    constructor
    · rintro (⟨q', hq', hok⟩ | hcur)
      · exact ⟨q', Nat.lt_succ_of_lt hq', hok⟩
      · exact ⟨q, Nat.lt_succ_self q, hcur⟩
    · rintro ⟨q', hq', hok⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with h1 | rfl
      · exact Or.inl ⟨q', h1, hok⟩
      · exact Or.inr hok

/-- Structural invariant on intermediate states `rem < (k + 1) * (scanLim + 1) + (vcLim + 1)`
within a single branch, used to prove polynomial intermediate state-size bounds. -/
theorem dkStep_branch_mid_inv (G : Graph) (i j thresh k branchBase scanLim vcLim : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hscan_all : ∀ D : List ℕ, (degenOrder (deleteVerts G D)).length *
      2 ^ degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)) ≤ scanLim)
    (digits : List ℕ) (hdig_len : digits.length = k) (ans : Bool)
    {rem : ℕ} (hrem : rem < (k + 1) * (scanLim + 1) + (vcLim + 1)) :
    let st := (dkStep G i j thresh k branchBase scanLim vcLim)^[rem]
      ((digits, 0, []), (0, (0, 0, [])), ([], ([], 0, true, false), ans))
    st.1.1 = digits ∧
    st.1.2.1 ≤ k + 1 ∧
    st.1.2.2.Nodup ∧ (∀ v ∈ st.1.2.2, v ∈ G.vertices) ∧
    st.2.1.1 ≤ max scanLim vcLim ∧
    st.2.1.2.1 ≤ G.distinctVertices.length ∧
    st.2.1.2.2.1 < 2 ^ degenBound G (degenOrder G) ∧
    st.2.1.2.2.2.Nodup ∧ (∀ v ∈ st.2.1.2.2.2, v ∈ G.vertices) ∧
    st.2.2.1.Nodup ∧ (∀ v ∈ st.2.2.1, v ∈ G.vertices) ∧ st.2.2.1.length ≤ thresh ∧
    st.2.2.2.1.1.length ≤ k ∧
    (∀ c ∈ st.2.2.2.1.1, c < 1 + thresh + 2 ^ thresh) ∧
    st.2.2.2.1.2.1 < 2 ^ thresh := by
  have hphaseA : ∀ m ≤ k,
      (dkStep G i j thresh k branchBase scanLim vcLim)^[m * (scanLim + 1)]
        ((digits, 0, []), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) =
        ((digits, m, (digits.take m).foldl (dkBranchApply G i j k thresh) []),
          (0, (0, 0, [])), ([], ([], 0, true, false), ans)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih (Nat.le_of_succ_le hm)]
      rw [dkStep_phaseA_one G i j thresh k branchBase scanLim vcLim digits _ m
        (Nat.lt_of_succ_le hm) ans (hscan_all _)]
      have hlt : m < digits.length := by omega
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.getD_eq_getElem _ _ hlt]
  by_cases hA : rem < (k + 1) * (scanLim + 1)
  · set ph := rem / (scanLim + 1)
    set tk := rem % (scanLim + 1)
    have hph_le : ph ≤ k := by
      have : ph < k + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      omega
    have htk_le : tk ≤ scanLim := Nat.lt_succ_iff.mp (Nat.mod_lt rem (Nat.succ_pos scanLim))
    have hrem_eq : rem = tk + ph * (scanLim + 1) := by
      have h1 := Nat.div_add_mod rem (scanLim + 1)
      dsimp only [ph, tk]
      linarith
    dsimp only
    rw [hrem_eq, Function.iterate_add_apply, hphaseA ph hph_le,
      dkStep_scan_iter G i j thresh k branchBase scanLim vcLim digits _ ph hph_le ans htk_le]
    set D := (digits.take ph).foldl (dkBranchApply G i j k thresh) []
    set curG := deleteVerts G D
    obtain ⟨hDnd, hDmem, _⟩ :=
      dkBranchApply_foldl_inv hi hj (digits.take ph) [] List.nodup_nil (fun _ h => by cases h)
    have hpos := paddedScanStep_pos_le curG (degenOrder curG) (degenBound curG (degenOrder curG))
      (branchXStep i j thresh) [] tk
    have hacc := paddedScanStep_branchX_inv curG i j thresh tk
    have hord_le : (degenOrder curG).length ≤ G.distinctVertices.length := by
      rw [length_degenOrder]; exact length_distinctVertices_deleteVerts_le G D
    have hdeg_le : degenBound curG (degenOrder curG) ≤ degenBound G (degenOrder G) := by
      rw [degenBound_eq_graphDegeneracy, degenBound_eq_graphDegeneracy]
      exact graphDegeneracy_deleteVerts_le G D
    have hpow_le : 2 ^ degenBound curG (degenOrder curG) ≤ 2 ^ degenBound G (degenOrder G) :=
      Nat.pow_le_pow_right (by omega) hdeg_le
    dsimp only
    refine ⟨rfl, by omega, hDnd, hDmem, htk_le.trans (le_max_left _ _),
      hpos.1.trans hord_le, hpos.2.trans_le hpow_le, hacc.1,
      (fun v hv => (mem_deleteVerts_vertices.mp (hacc.2 v hv)).1),
      List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
      (fun _ h => by cases h), Nat.two_pow_pos _⟩
  · set tk := rem - (k + 1) * (scanLim + 1)
    have htk_le : tk ≤ vcLim := by omega
    have hrem_eq : rem = tk + (scanLim + 1) + k * (scanLim + 1) := by
      have h1 : (k + 1) * (scanLim + 1) ≤ rem := Nat.le_of_not_lt hA
      have h2 : (k + 1) * (scanLim + 1) = k * (scanLim + 1) + (scanLim + 1) := Nat.succ_mul ..
      dsimp only [tk]
      omega
    dsimp only
    rw [hrem_eq, Function.iterate_add_apply, Function.iterate_add_apply]
    have hA_end := hphaseA k le_rfl
    rw [List.take_of_length_le hdig_len.le] at hA_end
    rw [hA_end]
    set D := digits.foldl (dkBranchApply G i j k thresh) []
    set curG := deleteVerts G D
    set X := findBranchSetX curG i j thresh
    obtain ⟨hDnd, hDmem, _⟩ :=
      dkBranchApply_foldl_inv hi hj digits [] List.nodup_nil (fun _ h => by cases h)
    have hX_eq : ((paddedScanStep curG (degenOrder curG) (degenBound curG (degenOrder curG))
        (branchXStep i j thresh))^[scanLim] (0, 0, [])).2.2 = X := by
      rw [paddedScanStep_eq_scanBicliques _ _ _ (hscan_all D), ← findBranchSetX_eq_scanBicliques]
    have hmid : (dkStep G i j thresh k branchBase scanLim vcLim)^[scanLim + 1]
        ((digits, k, D), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) =
        if X.length < thresh then
          if X.length ≤ k - D.length then
            ((digits, k + 1, D), (0, (0, 0, [])), ([], ([], 0, true, false), true))
          else
            ((digits, k + 1, D), (0, (0, 0, [])),
              (X, (List.replicate (k - D.length) 0, 0, true, false), ans))
        else
          ((digits, k + 1, D), (0, (0, 0, [])), ([], ([], 0, true, false), ans)) := by
      rw [Function.iterate_succ_apply',
        dkStep_scan_iter G i j thresh k branchBase scanLim vcLim digits D k le_rfl ans le_rfl]
      unfold dkStep
      simp only [le_rfl, lt_irrefl, ↓reduceIte, hX_eq, curG]
    rw [hmid]
    by_cases hXlt : X.length < thresh
    · simp only [hXlt, ↓reduceIte]
      by_cases hXle : X.length ≤ k - D.length
      · simp only [hXle, ↓reduceIte]
        rw [dkStep_phaseB_iter G i j thresh k branchBase scanLim vcLim digits D [] _ true htk_le]
        dsimp only
        simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
        exact ⟨trivial, le_rfl, hDnd, hDmem, htk_le.trans (le_max_right _ _),
          Nat.zero_le _, Nat.two_pow_pos _, List.nodup_nil, (fun _ h => by cases h),
          List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
          (fun _ h => by cases h), Nat.two_pow_pos _⟩
      · have hklt : k - D.length < X.length := Nat.lt_of_not_ge hXle
        simp only [hXle, ↓reduceIte]
        rw [dkStep_phaseB_iter G i j thresh k branchBase scanLim vcLim digits D X _ ans htk_le]
        dsimp only
        simp only [hklt, ↓reduceIte]
        obtain ⟨hXnd, hXmem, _, _, _⟩ :=
          findBranchSetX_spec (G := curG) (i := i) (j := j) (threshold := thresh) hi hj
        have hsp := vcStep_spec (restrictToVC curG X) X i j
          (1 + X.length + 2 ^ X.length) (2 ^ X.length) (k - D.length) (Nat.two_pow_pos _) tk
        have hvc_len : ((vcStep (restrictToVC curG X) X i j
            (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[tk]
            (List.replicate (k - D.length) 0, 0, true, false)).1.length = k - D.length := by
          rw [hsp.1]
          simpa using length_iterate_nextOdometer _ _ (List.replicate (k - D.length) 0)
        have hvc_lt : ∀ c ∈ ((vcStep (restrictToVC curG X) X i j
            (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[tk]
            (List.replicate (k - D.length) 0, 0, true, false)).1,
            c < 1 + thresh + 2 ^ thresh := by
          rw [hsp.1]
          intro c hc
          have h1 := iterate_nextOdometer_lt (by omega : 1 ≤ 1 + X.length + 2 ^ X.length) _
            (fun d hd => by rw [(List.mem_replicate.mp hd).2]; omega) c hc
          have hpow : 2 ^ X.length ≤ 2 ^ thresh := Nat.pow_le_pow_right (by omega) hXlt.le
          omega
        have hvc_mask : ((vcStep (restrictToVC curG X) X i j
            (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[tk]
            (List.replicate (k - D.length) 0, 0, true, false)).2.1 < 2 ^ thresh := by
          rw [hsp.2.1]
          exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
            (Nat.pow_le_pow_right (by omega) hXlt.le)
        refine ⟨trivial, le_rfl, hDnd, hDmem, htk_le.trans (le_max_right _ _),
          Nat.zero_le _, Nat.two_pow_pos _, List.nodup_nil, (fun _ h => by cases h),
          hXnd, (fun v hv => (mem_deleteVerts_vertices.mp (hXmem v hv)).1), hXlt.le,
          ?_, hvc_lt, hvc_mask⟩
        change ((vcStep (restrictToVC curG X) X i j
          (1 + X.length + 2 ^ X.length) (2 ^ X.length))^[tk]
          (List.replicate (k - D.length) 0, 0, true, false)).1.length ≤ k
        omega
    · simp only [hXlt, ↓reduceIte]
      rw [dkStep_phaseB_iter G i j thresh k branchBase scanLim vcLim digits D [] _ ans htk_le]
      dsimp only
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
      exact ⟨trivial, le_rfl, hDnd, hDmem, htk_le.trans (le_max_right _ _),
        Nat.zero_le _, Nat.two_pow_pos _, List.nodup_nil, (fun _ h => by cases h),
        List.nodup_nil, (fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _,
        (fun _ h => by cases h), Nat.two_pow_pos _⟩

/-! ### Polynomial-time certificate for `dkStep` -/

/-- Encoding for `((G, i, j, thresh), (k, branchBase, scanLim, vcLim))`. -/
abbrev encDKParam :
    ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ↪ List Bool :=
  encPair
    (encPair encGraph (encPair encUnary (encPair encUnary encUnary)))
    (encPair encUnary (encPair encNat (encPair encNat encNat)))

/-- Encoding for `DKState`. -/
abbrev encDKState : DKState ↪ List Bool :=
  encPair
    (encPair (encList encNat) (encPair encUnary (encList encNat)))
    (encPair
      (encPair encNat (encPair encUnary (encPair encNat (encList encNat))))
      (encPair (encList encNat)
        (encPair (encPair (encList encNat) (encPair encNat (encPair encBool encBool))) encBool)))

/-- Encoded length decomposition for `encDKParam`. -/
theorem length_encDKParam (p : (Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :
    (encDKParam p).length =
      2 * (2 * (encGraph p.1.1).length + 1 +
          (2 * p.1.2.1 + 1 + (2 * p.1.2.2.1 + 1 + p.1.2.2.2))) + 1 +
      (2 * p.2.1 + 1 + (2 * (encNat p.2.2.1).length + 1 +
          (2 * (encNat p.2.2.2.1).length + 1 + (encNat p.2.2.2.2).length))) := by
  simp only [encDKParam, length_encPair, encUnary_apply, List.length_replicate]

/-- Encoded length decomposition for `encDKState`. -/
theorem length_encDKState (st : DKState) :
    (encDKState st).length =
      2 * (2 * (encList encNat st.1.1).length + 1 +
          (2 * st.1.2.1 + 1 + (encList encNat st.1.2.2).length)) + 1 +
      (2 * (2 * (encNat st.2.1.1).length + 1 +
          (2 * st.2.1.2.1 + 1 +
            (2 * (encNat st.2.1.2.2.1).length + 1 + (encList encNat st.2.1.2.2.2).length))) + 1 +
        (2 * (encList encNat st.2.2.1).length + 1 +
          (2 * (2 * (encList encNat st.2.2.2.1.1).length + 1 +
            (2 * (encNat st.2.2.2.1.2.1).length + 1 +
              (2 * (encBool st.2.2.2.1.2.2.1).length + 1 +
                (encBool st.2.2.2.1.2.2.2).length))) + 1 +
            (encBool st.2.2.2.2).length))) := by
  simp only [encDKState, length_encPair, encUnary_apply, List.length_replicate]

/-- Phase A branch-update helper (`D'`) is polynomial-time computable. -/
private theorem computableInPolyTime_dkPhaseAUpdate :
    ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ) × (List ℕ × ℕ × List ℕ × List ℕ)) =>
        let curG := deleteVerts p.1.1 p.2.2.2.1
        let X := p.2.2.2.2
        if X.length < p.1.2.1 then p.2.2.2.1
        else
          let W := dkBranchSet curG X p.1.2.2
          let c := p.2.1.getD p.2.2.1 0
          if c < W.length then W.getD c 0 :: p.2.2.2.1 else p.2.2.2.1)
      (encPair (encPair encGraph (encPair encUnary encUnary))
        (encPair (encList encNat) (encPair encUnary (encPair (encList encNat) (encList encNat)))))
      (encList encNat) := by
  let encIn := encPair (encPair encGraph (encPair encUnary encUnary))
    (encPair (encList encNat) (encPair encUnary (encPair (encList encNat) (encList encNat))))
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.1.1) encIn encGraph :=
    ((fst encGraph _).comp (fst _ _)).of_enc_eq fun _ => rfl
  have hthr : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.1.2.1) encIn encUnary :=
    ((fst encUnary encUnary).comp ((snd encGraph _).comp (fst _ _))).of_enc_eq fun _ => rfl
  have hk_u : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.1.2.2) encIn encUnary :=
    ((snd encUnary encUnary).comp ((snd encGraph _).comp (fst _ _))).of_enc_eq fun _ => rfl
  have hk_b : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.1.2.2) encIn encNat :=
    (unary_to_binary.comp hk_u).of_enc_eq fun _ => rfl
  have hdig : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.1)
      encIn (encList encNat) := ((fst (encList encNat) _).comp (snd _ _)).of_enc_eq fun _ => rfl
  have hph_u : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.2.1) encIn encUnary :=
    ((fst encUnary _).comp ((snd (encList encNat) _).comp (snd _ _))).of_enc_eq fun _ => rfl
  have hph_b : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.2.1) encIn encNat :=
    (unary_to_binary.comp hph_u).of_enc_eq fun _ => rfl
  have hD : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.2.2.1)
      encIn (encList encNat) :=
    ((fst (encList encNat) _).comp ((snd encUnary _).comp
      ((snd (encList encNat) _).comp (snd _ _)))).of_enc_eq fun _ => rfl
  have hX : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.2.2.2)
      encIn (encList encNat) :=
    ((snd (encList encNat) _).comp ((snd encUnary _).comp
      ((snd (encList encNat) _).comp (snd _ _)))).of_enc_eq fun _ => rfl
  have hcurG := (computableInPolyTime_deleteVerts.comp (hG.prod hD)).of_enc_eq fun _ => rfl
  have hW := (computableInPolyTime_dkBranchSet.comp ((hcurG.prod hX).prod hk_b)).of_enc_eq
    fun _ => rfl
  have hc : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ) × _ => p.2.1.getD p.2.2.1 0)
      encIn encNat := (listGetD_binary (encA := encNat) (0 : ℕ) hdig hph_b).of_enc_eq fun _ => rfl
  have hWlen_b := (unary_to_binary.comp ((length_list encNat).comp hW)).of_enc_eq fun _ => rfl
  have hcond_c := (binary_lt.comp (hc.prod hWlen_b)).of_enc_eq fun _ => rfl
  have hw := (listGetD_binary (encA := encNat) (0 : ℕ) hW hc).of_enc_eq fun _ => rfl
  have hbr_else : ComputableInPolyTime
      (fun p : (Graph × ℕ × ℕ) × (List ℕ × ℕ × List ℕ × List ℕ) =>
        let W := dkBranchSet (deleteVerts p.1.1 p.2.2.2.1) p.2.2.2.2 p.1.2.2
        let c := p.2.1.getD p.2.2.1 0
        if c < W.length then W.getD c 0 :: p.2.2.2.1 else p.2.2.2.1)
      encIn (encList encNat) :=
    (ComputableInPolyTime.ite hcond_c ((cons encNat).comp (hw.prod hD)) hD).of_enc_eq
      fun _ => by simp only [Function.comp_apply, decide_eq_true_eq]
  have hcond_X := (unary_lt.comp (((length_list encNat).comp hX).prod hthr)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.ite hcond_X hD hbr_else).of_enc_eq fun _ => by
    simp only [Function.comp_apply, decide_eq_true_eq]

/-- Phase B `vcStep` helper is polynomial-time computable. -/
private theorem computableInPolyTime_dkPhaseBStep :
    ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × DKVCState)) =>
        let curG := deleteVerts p.1.1 p.2.1
        let vcX := p.2.2.1
        if p.1.2.2.2 - p.2.1.length < vcX.length then
          vcStep (restrictToVC curG vcX) vcX p.1.2.1 p.1.2.2.1
            (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length) p.2.2.2
        else p.2.2.2)
      (encPair (encPair encGraph (encPair encUnary (encPair encUnary encUnary)))
        (encPair (encList encNat)
          (encPair (encList encNat)
            (encPair (encList encNat) (encPair encNat (encPair encBool encBool))))))
      (encPair (encList encNat) (encPair encNat (encPair encBool encBool))) := by
  let encVC := encPair (encList encNat) (encPair encNat (encPair encBool encBool))
  let encIn := encPair (encPair encGraph (encPair encUnary (encPair encUnary encUnary)))
    (encPair (encList encNat) (encPair (encList encNat) encVC))
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ × ℕ) × _ => p.1.1) encIn encGraph :=
    ((fst encGraph _).comp (fst _ _)).of_enc_eq fun _ => rfl
  have hi_b : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ × ℕ) × _ => p.1.2.1) encIn encNat :=
    (unary_to_binary.comp ((fst encUnary _).comp ((snd encGraph _).comp (fst _ _)))).of_enc_eq
      fun _ => rfl
  have hj_b : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ × ℕ) × _ => p.1.2.2.1) encIn encNat :=
    (unary_to_binary.comp ((fst encUnary encUnary).comp
      ((snd encUnary _).comp ((snd encGraph _).comp (fst _ _))))).of_enc_eq fun _ => rfl
  have hk_u : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ × ℕ) × _ => p.1.2.2.2) encIn encUnary :=
    ((snd encUnary encUnary).comp ((snd encUnary _).comp
      ((snd encGraph _).comp (fst _ _)))).of_enc_eq fun _ => rfl
  have hD : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ × ℕ) × _ => p.2.1)
      encIn (encList encNat) := ((fst (encList encNat) _).comp (snd _ _)).of_enc_eq fun _ => rfl
  have hvcX : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ × ℕ) × _ => p.2.2.1)
      encIn (encList encNat) :=
    ((fst (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))).of_enc_eq fun _ => rfl
  have hvcSt : ComputableInPolyTime (fun p : (Graph × ℕ × ℕ × ℕ) × _ => p.2.2.2) encIn encVC :=
    ((snd (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))).of_enc_eq fun _ => rfl
  have hcurG := (computableInPolyTime_deleteVerts.comp (hG.prod hD)).of_enc_eq fun _ => rfl
  have hrG := (computableInPolyTime_restrictToVC.comp (hcurG.prod hvcX)).of_enc_eq fun _ => rfl
  have hXlen_u := ((length_list encNat).comp hvcX).of_enc_eq fun _ => rfl
  have hXlen_b := (unary_to_binary.comp hXlen_u).of_enc_eq fun _ => rfl
  have hpowX := (binary_two_pow.comp hXlen_u).of_enc_eq fun _ => rfl
  have hbaseX := (binary_add.comp
    ((binary_add.comp ((const 1).prod hXlen_b)).prod hpowX)).of_enc_eq fun _ => rfl
  have hstep := (computableInPolyTime_vcStep.comp
    (((hrG.prod hvcX).prod (hi_b.prod (hj_b.prod (hbaseX.prod hpowX)))).prod hvcSt)).of_enc_eq
    fun _ => rfl
  have hkrem := (unary_sub.comp (hk_u.prod ((length_list encNat).comp hD))).of_enc_eq fun _ => rfl
  have hcond := (unary_lt.comp (hkrem.prod hXlen_u)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.ite hcond hstep hvcSt).of_enc_eq fun q => by
    simp only [Function.comp_apply, decide_eq_true_eq]

/-- `dkStep` is computable in polynomial time. -/
theorem computableInPolyTime_dkStep :
    ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        dkStep p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2
          p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair encDKParam encDKState) encDKState := by
  let encIn := encPair encDKParam encDKState
  let encScan := encPair encUnary (encPair encNat (encList encNat))
  let encVC := encPair (encList encNat) (encPair encNat (encPair encBool encBool))
  have hP := fst encDKParam encDKState
  have hS := snd encDKParam encDKState
  have hG : ComputableInPolyTime (fun p : _ × DKState => p.1.1.1) encIn encGraph :=
    ((fst encGraph _).comp ((fst _ _).comp hP)).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime (fun p : _ × DKState => p.1.1.2.1) encIn encUnary :=
    ((fst encUnary _).comp ((snd encGraph _).comp ((fst _ _).comp hP))).of_enc_eq fun _ => rfl
  have hj : ComputableInPolyTime (fun p : _ × DKState => p.1.1.2.2.1) encIn encUnary :=
    ((fst encUnary encUnary).comp ((snd encUnary _).comp
      ((snd encGraph _).comp ((fst _ _).comp hP)))).of_enc_eq fun _ => rfl
  have hthr : ComputableInPolyTime (fun p : _ × DKState => p.1.1.2.2.2) encIn encUnary :=
    ((snd encUnary encUnary).comp ((snd encUnary _).comp
      ((snd encGraph _).comp ((fst _ _).comp hP)))).of_enc_eq fun _ => rfl
  have hk : ComputableInPolyTime (fun p : _ × DKState => p.1.2.1) encIn encUnary :=
    ((fst encUnary _).comp ((snd _ _).comp hP)).of_enc_eq fun _ => rfl
  have hB : ComputableInPolyTime (fun p : _ × DKState => p.1.2.2.1) encIn encNat :=
    ((fst encNat _).comp ((snd encUnary _).comp ((snd _ _).comp hP))).of_enc_eq fun _ => rfl
  have hscanLim : ComputableInPolyTime (fun p : _ × DKState => p.1.2.2.2.1) encIn encNat :=
    ((fst encNat encNat).comp ((snd encNat _).comp
      ((snd encUnary _).comp ((snd _ _).comp hP)))).of_enc_eq fun _ => rfl
  have hvcLim : ComputableInPolyTime (fun p : _ × DKState => p.1.2.2.2.2) encIn encNat :=
    ((snd encNat encNat).comp ((snd encNat _).comp
      ((snd encUnary _).comp ((snd _ _).comp hP)))).of_enc_eq fun _ => rfl
  have hdig : ComputableInPolyTime (fun p : _ × DKState => p.2.1.1) encIn (encList encNat) :=
    ((fst (encList encNat) _).comp ((fst _ _).comp hS)).of_enc_eq fun _ => rfl
  have hph : ComputableInPolyTime (fun p : _ × DKState => p.2.1.2.1) encIn encUnary :=
    ((fst encUnary _).comp ((snd (encList encNat) _).comp ((fst _ _).comp hS))).of_enc_eq
      fun _ => rfl
  have hD : ComputableInPolyTime (fun p : _ × DKState => p.2.1.2.2) encIn (encList encNat) :=
    ((snd encUnary _).comp ((snd (encList encNat) _).comp ((fst _ _).comp hS))).of_enc_eq
      fun _ => rfl
  have htick : ComputableInPolyTime (fun p : _ × DKState => p.2.2.1.1) encIn encNat :=
    ((fst encNat _).comp ((fst _ _).comp ((snd _ _).comp hS))).of_enc_eq fun _ => rfl
  have hsc : ComputableInPolyTime (fun p : _ × DKState => p.2.2.1.2) encIn encScan :=
    ((snd encNat _).comp ((fst _ _).comp ((snd _ _).comp hS))).of_enc_eq fun _ => rfl
  have hXacc : ComputableInPolyTime (fun p : _ × DKState => p.2.2.1.2.2.2)
      encIn (encList encNat) :=
    ((snd encNat _).comp ((snd encUnary _).comp hsc)).of_enc_eq fun _ => rfl
  have hvcX : ComputableInPolyTime (fun p : _ × DKState => p.2.2.2.1) encIn (encList encNat) :=
    ((fst (encList encNat) _).comp ((snd _ _).comp ((snd _ _).comp hS))).of_enc_eq fun _ => rfl
  have hvcSt : ComputableInPolyTime (fun p : _ × DKState => p.2.2.2.2.1) encIn encVC :=
    ((fst encVC encBool).comp ((snd (encList encNat) _).comp
      ((snd _ _).comp ((snd _ _).comp hS)))).of_enc_eq fun _ => rfl
  have hans : ComputableInPolyTime (fun p : _ × DKState => p.2.2.2.2.2) encIn encBool :=
    ((snd encVC encBool).comp ((snd (encList encNat) _).comp
      ((snd _ _).comp ((snd _ _).comp hS)))).of_enc_eq fun _ => rfl
  have hcurG := (computableInPolyTime_deleteVerts.comp (hG.prod hD)).of_enc_eq fun _ => rfl
  have hcurOrd := (computableInPolyTime_degenOrder.comp hcurG).of_enc_eq fun _ => rfl
  have hcurD := (computableInPolyTime_degenBound.comp (hcurG.prod hcurOrd)).of_enc_eq fun _ => rfl
  have htick1 := (binary_add.comp (htick.prod (const 1))).of_enc_eq fun _ => rfl
  have hph1 := (unary_add.comp (hph.prod (const 1))).of_enc_eq fun _ => rfl
  have hk1 := (unary_add.comp (hk.prod (const 1))).of_enc_eq fun _ => rfl
  have hsc0 : ComputableInPolyTime (fun _ : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
      ((0 : ℕ), (0 : ℕ), ([] : List ℕ))) encIn encScan :=
    const (encOut := encScan) (0, 0, [])
  have hvc0 : ComputableInPolyTime (fun _ : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
      (([] : List ℕ), (0 : ℕ), true, false)) encIn encVC :=
    const (encOut := encVC) ([], 0, true, false)
  -- Subcase 1a: `tick < scanLim`
  have hsc' : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        paddedScanStep (deleteVerts p.1.1.1 p.2.1.2.2)
          (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2))
          (degenBound (deleteVerts p.1.1.1 p.2.1.2.2) (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2)))
          (branchXStep p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2) p.2.2.1.2)
      encIn encScan :=
    ((computableInPolyTime_paddedScanStep (f := fun q : ℕ × ℕ × ℕ => branchXStep q.1 q.2.1 q.2.2)
      computableInPolyTime_branchXStep).comp
      (((hi.prod (hj.prod hthr)).prod (hcurG.prod (hcurOrd.prod hcurD))).prod hsc)).of_enc_eq
      fun _ => rfl
  have h1a : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        ((p.2.1.1, p.2.1.2.1, p.2.1.2.2),
          (p.2.2.1.1 + 1, paddedScanStep (deleteVerts p.1.1.1 p.2.1.2.2)
            (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2))
            (degenBound (deleteVerts p.1.1.1 p.2.1.2.2)
              (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2)))
            (branchXStep p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2) p.2.2.1.2),
          (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)))
      encIn encDKState :=
    ((hdig.prod (hph.prod hD)).prod ((htick1.prod hsc').prod
      (hvcX.prod (hvcSt.prod hans)))).of_enc_eq fun _ => rfl
  -- Subcase 1b: `phase < k`
  have hD' := (computableInPolyTime_dkPhaseAUpdate.comp
    ((hG.prod (hthr.prod hk)).prod (hdig.prod (hph.prod (hD.prod hXacc))))).of_enc_eq fun _ => rfl
  have h1b : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        let curG := deleteVerts p.1.1.1 p.2.1.2.2
        let X := p.2.2.1.2.2.2
        let D' := if X.length < p.1.1.2.2.2 then p.2.1.2.2
          else let W := dkBranchSet curG X p.1.2.1
            let c := p.2.1.1.getD p.2.1.2.1 0
            if c < W.length then W.getD c 0 :: p.2.1.2.2 else p.2.1.2.2
        ((p.2.1.1, p.2.1.2.1 + 1, D'), (0, (0, 0, [])), (p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)))
      encIn encDKState :=
    ((hdig.prod (hph1.prod hD')).prod (((const 0).prod hsc0).prod
      (hvcX.prod (hvcSt.prod hans)))).of_enc_eq fun _ => rfl
  -- Subcase 1c: `phase = k`
  have hkrem := (unary_sub.comp (hk.prod ((length_list encNat).comp hD))).of_enc_eq fun _ => rfl
  have hXlen := ((length_list encNat).comp hXacc).of_enc_eq fun _ => rfl
  have hrep : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        List.replicate (p.1.2.1 - p.2.1.2.2.length) (0 : ℕ))
      encIn (encList encNat) :=
    (ComputableInPolyTime.replicate hkrem (const (encOut := encNat) 0)).of_enc_eq fun _ => rfl
  have h1c_yes : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        ((p.2.1.1, p.1.2.1 + 1, p.2.1.2.2), (0, (0, 0, [])),
          (([] : List ℕ), (([] : List ℕ), 0, true, false), true)))
      encIn encDKState :=
    ((hdig.prod (hk1.prod hD)).prod (((const 0).prod hsc0).prod
      ((const []).prod (hvc0.prod (const true))))).of_enc_eq fun _ => rfl
  have h1c_vc : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        ((p.2.1.1, p.1.2.1 + 1, p.2.1.2.2), (0, (0, 0, [])),
          (p.2.2.1.2.2.2, (List.replicate (p.1.2.1 - p.2.1.2.2.length) 0, 0, true, false),
            p.2.2.2.2.2)))
      encIn encDKState :=
    ((hdig.prod (hk1.prod hD)).prod (((const 0).prod hsc0).prod
      (hXacc.prod ((hrep.prod ((const 0).prod ((const true).prod (const false)))).prod
        hans)))).of_enc_eq fun _ => rfl
  have h1c_no : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        ((p.2.1.1, p.1.2.1 + 1, p.2.1.2.2), (0, (0, 0, [])),
          (([] : List ℕ), (([] : List ℕ), 0, true, false), p.2.2.2.2.2)))
      encIn encDKState :=
    ((hdig.prod (hk1.prod hD)).prod (((const 0).prod hsc0).prod
      ((const []).prod (hvc0.prod hans)))).of_enc_eq fun _ => rfl
  have h1c := ComputableInPolyTime.ite (unary_lt.comp (hXlen.prod hthr))
    (ComputableInPolyTime.ite (unary_le.comp (hXlen.prod hkrem)) h1c_yes h1c_vc) h1c_no
  have hcase1 := ComputableInPolyTime.ite (binary_lt.comp (htick.prod hscanLim)) h1a
    (ComputableInPolyTime.ite (unary_lt.comp (hph.prod hk)) h1b h1c)
  -- Subcase 2a: `tick < vcLim`
  have hvcSt' := (computableInPolyTime_dkPhaseBStep.comp
    ((hG.prod (hi.prod (hj.prod hk))).prod (hD.prod (hvcX.prod hvcSt)))).of_enc_eq fun _ => rfl
  have h2a : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        let curG := deleteVerts p.1.1.1 p.2.1.2.2
        let vcX := p.2.2.2.1
        let vcSt' := if p.1.2.1 - p.2.1.2.2.length < vcX.length then
          vcStep (restrictToVC curG vcX) vcX p.1.1.2.1 p.1.1.2.2.1
            (1 + vcX.length + 2 ^ vcX.length) (2 ^ vcX.length) p.2.2.2.2.1
          else p.2.2.2.2.1
        ((p.2.1.1, p.2.1.2.1, p.2.1.2.2), (p.2.2.1.1 + 1, p.2.2.1.2),
          (vcX, vcSt', p.2.2.2.2.2)))
      encIn encDKState :=
    ((hdig.prod (hph.prod hD)).prod ((htick1.prod hsc).prod
      (hvcX.prod (hvcSt'.prod hans)))).of_enc_eq fun _ => rfl
  -- Subcase 2b: end of branch
  have hnextDig := (computableInPolyTime_nextOdometer.comp (hB.prod hdig)).of_enc_eq fun _ => rfl
  have hvcFound : ComputableInPolyTime (fun p : _ × DKState => p.2.2.2.2.1.2.2.2) encIn encBool :=
    ((snd encBool encBool).comp
      ((snd encNat _).comp ((snd (encList encNat) _).comp hvcSt))).of_enc_eq fun _ => rfl
  have h2b : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × DKState =>
        ((nextOdometer p.1.2.2.1 p.2.1.1, 0, ([] : List ℕ)), (0, (0, 0, [])),
          (([] : List ℕ), (([] : List ℕ), 0, true, false),
            p.2.2.2.2.2 || p.2.2.2.2.1.2.2.2)))
      encIn encDKState :=
    ((hnextDig.prod ((const (encOut := encUnary) 0).prod (const []))).prod
      (((const 0).prod hsc0).prod
        ((const []).prod (hvc0.prod (bool_or.comp (hans.prod hvcFound)))))).of_enc_eq fun _ => rfl
  have hcase2 := ComputableInPolyTime.ite (binary_lt.comp (htick.prod hvcLim)) h2a h2b
  unfold dkStep
  exact (ComputableInPolyTime.ite (unary_le.comp (hph.prod hk)) hcase1 hcase2).of_enc_eq fun _ => by
    simp only [Function.comp_apply, decide_eq_true_eq]


end Papers.arxiv_2308_00501
