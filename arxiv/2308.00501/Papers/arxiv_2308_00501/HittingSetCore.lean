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

public import Papers.arxiv_2308_00501.Odometer

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Fixed-Cadence Biclique Finder and Hitting-Set Core Machine

This module proves **Proposition 4 (`\label{obs:hitting-set-case}`)**: \textsc{BFVD} can be
decided in $O^*(2^d \cdot (\max(1, i + j))^k)$ time (hence $O^*(4^d \cdot (\max(1, i + j))^k)$
time, which coincides with $O^*(4^d \cdot (i + j)^k)$ on all valid instances $1 \le i \le j$),
establishing fixed-parameter tractability with respect to $d + i + j + k$.

## Main definitions

* `Papers.«arxiv-2308.00501».hsScanStep`, `findBicliqueFixed`: fixed-cadence $O^*(2^d)$ biclique
  finder valid uniformly across vertex-deleted subgraphs of `G`.
* `Papers.«arxiv-2308.00501».hsBranchApply`, `hsFollow`: bounded-search-tree hitting-set branch
  evaluator.
* `Papers.«arxiv-2308.00501».hsStep`: flat single-loop step machine simulating the entire depth-`k`
  branching tree.

## Main results

* `Papers.«arxiv-2308.00501».findBicliqueFixed_spec`: soundness and completeness of
  `findBicliqueFixed`.
* `Papers.«arxiv-2308.00501».hsFollow_spec`: exact soundness and completeness of the hitting-set
  search tree.
* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_hittingSet_sharp`: sharp
  $O^*(2^d \cdot (\max(1, i + j))^k)$ bound.
* `Papers.«arxiv-2308.00501».bfvd_decidableInTimeO_hittingSet`: Proposition 4
  (`\label{obs:hitting-set-case}`).
* `Papers.«arxiv-2308.00501».bfvd_mem_FPT_dkij`:
  `BFVD ∈ FPT encBFVD (fun x => graphDegeneracy x.graph + x.i + x.j + x.k)`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Fixed-cadence biclique finder -/

/-- Record the vertex list of a `K_{i, j}` whenever `(A, B)` witnesses one. -/
def hsBicliqueStep (i j : ℕ) (A B : List ℕ) (acc : Option (List ℕ)) : Option (List ℕ) :=
  match acc with
  | some L => some L
  | none =>
    if A.length == i && decide (j ≤ B.length) then some (A ++ B.take j)
    else if A.length == j && decide (i ≤ B.length) then some (B.take i ++ A)
    else none

/-- One step of the fixed-cadence biclique scan with precomputed `pow2d = 2 ^ d`. -/
def hsScanStep (G : Graph) (ord : List ℕ) (i j pow2d : ℕ)
    (st : ℕ × ℕ × Option (List ℕ)) : ℕ × ℕ × Option (List ℕ) :=
  let r := st.1
  let mask := st.2.1
  let acc := st.2.2
  let A := subsetByMask (laterNeighbors G ord r) mask
  let B := commonNeighbors G A
  let acc' := hsBicliqueStep i j A B acc
  if mask + 1 < pow2d then (r, mask + 1, acc') else (r + 1, 0, acc')

/-- Fixed-cadence biclique finder running `n * 2 ^ d` scan steps on `G`. -/
def findBicliqueFixed (G : Graph) (i j n d : ℕ) : Option (List ℕ) :=
  ((hsScanStep G (degenOrder G) i j (2 ^ d))^[n * 2 ^ d] (0, 0, none)).2.2

/-- Exact `(r, mask)` odometer coordinates of `hsScanStep` after `t` ticks. -/
theorem hsScanStep_pos (G : Graph) (ord : List ℕ) (i j pow2d : ℕ) (hpow : 0 < pow2d) (t : ℕ) :
    let st := (hsScanStep G ord i j pow2d)^[t] (0, 0, none)
    st.1 = t / pow2d ∧ st.2.1 = t % pow2d := by
  induction t with
  | zero => simp
  | succ t ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    obtain ⟨hr, hm⟩ := ih
    set st := (hsScanStep G ord i j pow2d)^[t] (0, 0, none)
    dsimp only [hsScanStep]
    rw [hr, hm]
    have hlt : t % pow2d < pow2d := Nat.mod_lt t hpow
    split_ifs with hnext
    · have hdiv := Nat.div_add_mod t pow2d
      have hdecomp : t + 1 = (t % pow2d + 1) + pow2d * (t / pow2d) := by omega
      refine ⟨?_, ?_⟩
      · rw [hdecomp, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hnext, Nat.zero_add]
      · rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hnext]
    · have heq : t % pow2d + 1 = pow2d := by omega
      have hdiv := Nat.div_add_mod t pow2d
      have ht1 : t + 1 = (t / pow2d + 1) * pow2d := by
        calc t + 1 = pow2d * (t / pow2d) + (t % pow2d + 1) := by omega
          _ = pow2d * (t / pow2d) + pow2d := by rw [heq]
          _ = (t / pow2d + 1) * pow2d := by ring
      refine ⟨?_, ?_⟩
      · rw [ht1, Nat.mul_div_cancel _ hpow]
      · rw [ht1, Nat.mul_mod_left]

/-- Any `some L` produced by `hsScanStep` at any tick `t` is a duplicate-free vertex list of a
`K_{i, j}` in `G.induced`. -/
theorem hsScanStep_sound {G : Graph} {i j pow2d : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (t : ℕ) :
    ∀ L, ((hsScanStep G (degenOrder G) i j pow2d)^[t] (0, 0, none)).2.2 = some L →
      L.Nodup ∧ L.length = i + j ∧ (∀ v ∈ L, v ∈ G.vertices) ∧
      ∃ S T : Finset { u // u ∈ G.vertices },
        IsBiclique G.induced i j S T ∧ ∀ x, x ∈ S ∪ T ↔ x.1 ∈ L := by
  induction t with
  | zero => intro _ h; cases h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set st := (hsScanStep G (degenOrder G) i j pow2d)^[t] (0, 0, none)
    dsimp only [hsScanStep]
    have hstep : ∀ L,
        hsBicliqueStep i j (subsetByMask (laterNeighbors G (degenOrder G) st.1) st.2.1)
          (commonNeighbors G (subsetByMask (laterNeighbors G (degenOrder G) st.1) st.2.1))
          st.2.2 = some L →
        L.Nodup ∧ L.length = i + j ∧ (∀ v ∈ L, v ∈ G.vertices) ∧
        ∃ S T : Finset { u // u ∈ G.vertices },
          IsBiclique G.induced i j S T ∧ ∀ x, x ∈ S ∪ T ↔ x.1 ∈ L := by
      cases hacc : st.2.2 with
      | some L₀ =>
        intro L hL
        simp only [hsBicliqueStep, Option.some.injEq] at hL
        subst hL
        exact ih L₀ hacc
      | none =>
        set A := subsetByMask (laterNeighbors G (degenOrder G) st.1) st.2.1
        set B := commonNeighbors G A
        have hlat_nd : (laterNeighbors G (degenOrder G) st.1).Nodup :=
          nodup_laterNeighbors (nodup_degenOrder G) st.1
        have hAnd : A.Nodup := nodup_subsetByMask hlat_nd st.2.1
        have hBnd : B.Nodup := nodup_commonNeighbors G A
        have hA : ∀ a ∈ A, a ∈ G.vertices := fun a ha => by
          have h1 : a ∈ laterNeighbors G (degenOrder G) st.1 :=
            (subsetByMask_sublist _ _).subset ha
          exact mem_degenOrder_iff.mp (List.mem_of_mem_drop (mem_laterNeighbors_iff.mp h1).1)
        have hB : ∀ b ∈ B, b ∈ G.vertices := fun b hb => (mem_commonNeighbors_iff.mp hb).1
        have hadj : ∀ a ∈ A, ∀ b ∈ B, G.adjBool a b = true := fun a ha b hb =>
          (mem_commonNeighbors_iff.mp hb).2 a ha
        intro L hL
        dsimp only [hsBicliqueStep] at hL
        split_ifs at hL with h1 h2
        · simp only [Option.some.injEq] at hL
          subst hL
          have hAi : A.length = i := by simpa using ((Bool.and_eq_true _ _).mp h1).1
          have hBj : j ≤ B.length := by simpa using ((Bool.and_eq_true _ _).mp h1).2
          have hdisjAB : ∀ a ∈ A, ∀ b ∈ B.take j, a ≠ b := fun a ha b hb heq => by
            have htr := hadj a ha b (List.mem_of_mem_take hb)
            rw [heq] at htr; simp at htr
          have hndL : (A ++ B.take j).Nodup :=
            List.nodup_append.mpr ⟨hAnd, hBnd.take, hdisjAB⟩
          have hlenL : (A ++ B.take j).length = i + j := by
            rw [List.length_append, hAi, List.length_take, Nat.min_eq_left hBj]
          have hmemL : ∀ v ∈ A ++ B.take j, v ∈ G.vertices := fun v hv => by
            rcases List.mem_append.mp hv with h | h
            · exact hA v h
            · exact hB v (List.mem_of_mem_take h)
          obtain ⟨S, T, hST, hS, hT⟩ := exists_biclique_of_pair hAnd hBnd.take hA
            (fun b hb => hB b (List.mem_of_mem_take hb))
            (fun a ha b hb => hadj a ha b (List.mem_of_mem_take hb))
            hAi (by rw [List.length_take, Nat.min_eq_left hBj]) hj
          have hT_eq : ∀ x : { u // u ∈ G.vertices }, x ∈ T ↔ x.1 ∈ B.take j := by
            classical
            have hsub : T.image Subtype.val ⊆ (B.take j).toFinset := by
              intro v hv
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
              exact List.mem_toFinset.mpr (hT y hy)
            have hcard_eq : (T.image Subtype.val).card = (B.take j).toFinset.card := by
              rw [Finset.card_image_of_injective T Subtype.val_injective,
                (isBiclique_iff.mp hST).2.2.1,
                List.toFinset_card_of_nodup hBnd.take, List.length_take, Nat.min_eq_left hBj]
            have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
            intro x
            refine ⟨hT x, fun hx => ?_⟩
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (heq ▸ List.mem_toFinset.mpr hx)
            exact Subtype.ext hyx ▸ hy
          refine ⟨hndL, hlenL, hmemL, S, T, hST, fun x => ?_⟩
          rw [Finset.mem_union, List.mem_append, hS x, hT_eq x]
        · simp only [Option.some.injEq] at hL
          subst hL
          have hAj : A.length = j := by simpa using ((Bool.and_eq_true _ _).mp h2).1
          have hBi : i ≤ B.length := by simpa using ((Bool.and_eq_true _ _).mp h2).2
          have hdisjBA : ∀ b ∈ B.take i, ∀ a ∈ A, b ≠ a := fun b hb a ha heq => by
            have htr := hadj a ha b (List.mem_of_mem_take hb)
            rw [heq] at htr; simp at htr
          have hndL : (B.take i ++ A).Nodup :=
            List.nodup_append.mpr ⟨hBnd.take, hAnd, hdisjBA⟩
          have hlenL : (B.take i ++ A).length = i + j := by
            rw [List.length_append, List.length_take, Nat.min_eq_left hBi, hAj]
          have hmemL : ∀ v ∈ B.take i ++ A, v ∈ G.vertices := fun v hv => by
            rcases List.mem_append.mp hv with h | h
            · exact hB v (List.mem_of_mem_take h)
            · exact hA v h
          obtain ⟨T, S, hTS, hT, hS⟩ := exists_biclique_of_pair hAnd hBnd.take hA
            (fun b hb => hB b (List.mem_of_mem_take hb))
            (fun a ha b hb => hadj a ha b (List.mem_of_mem_take hb))
            hAj (by rw [List.length_take, Nat.min_eq_left hBi]) hi
          have hS_eq : ∀ x : { u // u ∈ G.vertices }, x ∈ S ↔ x.1 ∈ B.take i := by
            classical
            have hsub : S.image Subtype.val ⊆ (B.take i).toFinset := by
              intro v hv
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
              exact List.mem_toFinset.mpr (hS y hy)
            have hcard_eq : (S.image Subtype.val).card = (B.take i).toFinset.card := by
              rw [Finset.card_image_of_injective S Subtype.val_injective,
                (isBiclique_iff.mp hTS).2.2.1,
                List.toFinset_card_of_nodup hBnd.take, List.length_take, Nat.min_eq_left hBi]
            have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
            intro x
            refine ⟨hS x, fun hx => ?_⟩
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (heq ▸ List.mem_toFinset.mpr hx)
            exact Subtype.ext hyx ▸ hy
          refine ⟨hndL, hlenL, hmemL, S, T, hTS.symm, fun x => ?_⟩
          rw [Finset.mem_union, List.mem_append, hS_eq x, hT x]
    split_ifs <;> exact hstep

/-- Exact soundness and completeness of `findBicliqueFixed` whenever `G.distinctVertices.length ≤ n`
and `degenBound G (degenOrder G) ≤ d`. -/
theorem findBicliqueFixed_spec {G : Graph} {i j n d : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hn : G.distinctVertices.length ≤ n) (hd : degenBound G (degenOrder G) ≤ d) :
    (∀ L, findBicliqueFixed G i j n d = some L →
      L.Nodup ∧ L.length = i + j ∧ (∀ v ∈ L, v ∈ G.vertices) ∧
      ∃ S T : Finset { u // u ∈ G.vertices },
        IsBiclique G.induced i j S T ∧ ∀ x, x ∈ S ∪ T ↔ x.1 ∈ L) ∧
    (findBicliqueFixed G i j n d = none ↔ IsBicliqueFree G.induced i j) := by
  have hsound := hsScanStep_sound (G := G) (pow2d := 2 ^ d) hi hj (n * 2 ^ d)
  refine ⟨hsound, ?_⟩
  rw [isBicliqueFree_iff]
  constructor
  · intro hnone hhas
    obtain ⟨S, T, hST⟩ := hasBiclique_iff.mp hhas
    obtain ⟨r, hr, mask, hmask_cur, hcase⟩ := exists_degen_mask_of_isBiclique hi hj hST
    have hpow : 0 < 2 ^ d := Nat.two_pow_pos d
    have hmask : mask < 2 ^ d := hmask_cur.trans_le (Nat.pow_le_pow_right (by omega) hd)
    have hr_n : r < n := (length_degenOrder G ▸ hr).trans_le hn
    let t₀ := r * 2 ^ d + mask
    have ht₀_le : t₀ + 1 ≤ n * 2 ^ d := by
      have hr1 : (r + 1) * 2 ^ d ≤ n * 2 ^ d := Nat.mul_le_mul_right _ hr_n
      calc t₀ + 1 = r * 2 ^ d + (mask + 1) := by omega
        _ ≤ r * 2 ^ d + 2 ^ d := Nat.add_le_add_left hmask _
        _ = (r + 1) * 2 ^ d := by ring
        _ ≤ n * 2 ^ d := hr1
    have hhit : (((hsScanStep G (degenOrder G) i j (2 ^ d))^[t₀ + 1]
        (0, 0, none)).2.2).isSome = true := by
      rw [Function.iterate_succ_apply']
      have hpos := hsScanStep_pos G (degenOrder G) i j (2 ^ d) hpow t₀
      have hdiv : t₀ / 2 ^ d = r := by
        rw [show t₀ = mask + 2 ^ d * r by dsimp only [t₀]; ring,
          Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hmask, Nat.zero_add]
      have hmod : t₀ % 2 ^ d = mask := by
        rw [show t₀ = mask + 2 ^ d * r by dsimp only [t₀]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmask]
      set st := (hsScanStep G (degenOrder G) i j (2 ^ d))^[t₀] (0, 0, none)
      dsimp only [hsScanStep]
      rw [hpos.1, hpos.2, hdiv, hmod]
      have hacc : (hsBicliqueStep i j (subsetByMask (laterNeighbors G (degenOrder G) r) mask)
          (commonNeighbors G (subsetByMask (laterNeighbors G (degenOrder G) r) mask))
          st.2.2).isSome = true := by
        cases st.2.2 with
        | some L => rfl
        | none =>
          dsimp only [hsBicliqueStep]
          rcases hcase with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
          · have hc : ((subsetByMask (laterNeighbors G (degenOrder G) r) mask).length == i &&
                decide (j ≤ (commonNeighbors G
                  (subsetByMask (laterNeighbors G (degenOrder G) r) mask)).length)) = true := by
              simp [h1, h2]
            simp [hc]
          · have hc : ((subsetByMask (laterNeighbors G (degenOrder G) r) mask).length == j &&
                decide (i ≤ (commonNeighbors G
                  (subsetByMask (laterNeighbors G (degenOrder G) r) mask)).length)) = true := by
              simp [h1, h2]
            simp only [hc, ↓reduceIte]
            split_ifs <;> rfl
      split_ifs <;> exact hacc
    have hmono : ∀ m, (((hsScanStep G (degenOrder G) i j (2 ^ d))^[t₀ + 1 + m]
        (0, 0, none)).2.2).isSome = true := by
      intro m
      induction m with
      | zero => simpa using hhit
      | succ m ih =>
        rw [show t₀ + 1 + (m + 1) = (t₀ + 1 + m) + 1 by omega, Function.iterate_succ_apply']
        set st := (hsScanStep G (degenOrder G) i j (2 ^ d))^[t₀ + 1 + m] (0, 0, none)
        dsimp only [hsScanStep]
        cases hst : st.2.2 with
        | none => rw [hst] at ih; simp at ih
        | some L => split_ifs <;> rfl
    have hsome := hmono (n * 2 ^ d - (t₀ + 1))
    rw [show t₀ + 1 + (n * 2 ^ d - (t₀ + 1)) = n * 2 ^ d by omega] at hsome
    change (findBicliqueFixed G i j n d).isSome = true at hsome
    rw [hnone] at hsome
    simp at hsome
  · intro hfree
    cases h : findBicliqueFixed G i j n d with
    | none => rfl
    | some L =>
      obtain ⟨_, _, _, S, T, hST, _⟩ := hsound L h
      exact (hfree (hasBiclique_iff.mpr ⟨S, T, hST⟩)).elim

/-! ### Bounded search tree (`hsBranchApply` and `hsFollow`) -/

/-- Apply one branching choice `c` to the current deletion set `D`: find a biclique in
`deleteVerts G D` via `findBicliqueFixed`, and delete its `c`-th vertex. -/
def hsBranchApply (G : Graph) (i j n d : ℕ) (D : List ℕ) (c : ℕ) : List ℕ :=
  match findBicliqueFixed (deleteVerts G D) i j n d with
  | none => D
  | some L =>
    let v := L.getD c 0
    if D.any (· == v) then D else v :: D

/-- Evaluate a branch path `digits` of hitting-set choices and test whether the residual graph is
`K_{i, j}`-free. -/
def hsFollow (G : Graph) (i j n d : ℕ) (digits : List ℕ) : Bool :=
  let D := digits.foldl (hsBranchApply G i j n d) []
  (findBicliqueFixed (deleteVerts G D) i j n d).isNone

/-- Invariant of `hsBranchApply` across any list of choices: the accumulated deletion set `D` stays
duplicate-free, lies in `G.vertices`, and grows by at most `cs.length`. -/
theorem hsBranchApply_foldl_inv {G : Graph} {i j n d : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hn : G.distinctVertices.length ≤ n) (hd : degenBound G (degenOrder G) ≤ d)
    (cs acc : List ℕ) (hacc_nd : acc.Nodup) (hacc_mem : ∀ v ∈ acc, v ∈ G.vertices)
    (hcs : ∀ c ∈ cs, c < i + j) :
    let res := cs.foldl (hsBranchApply G i j n d) acc
    res.Nodup ∧ (∀ v ∈ res, v ∈ G.vertices) ∧ res.length ≤ acc.length + cs.length := by
  induction cs generalizing acc with
  | nil => exact ⟨hacc_nd, hacc_mem, by simp⟩
  | cons c cs ih =>
    dsimp only [List.foldl_cons]
    have hc_lt : c < i + j := hcs c (List.mem_cons_self ..)
    have hstep_ok : (hsBranchApply G i j n d acc c).Nodup ∧
        (∀ v ∈ hsBranchApply G i j n d acc c, v ∈ G.vertices) ∧
        (hsBranchApply G i j n d acc c).length ≤ acc.length + 1 := by
      unfold hsBranchApply
      cases hfb : findBicliqueFixed (deleteVerts G acc) i j n d with
      | none => exact ⟨hacc_nd, hacc_mem, Nat.le_succ _⟩
      | some L =>
        have hn' : (deleteVerts G acc).distinctVertices.length ≤ n :=
          (length_distinctVertices_deleteVerts_le G acc).trans hn
        have hd' : degenBound (deleteVerts G acc) (degenOrder (deleteVerts G acc)) ≤ d := by
          rw [degenBound_eq_graphDegeneracy]
          exact (graphDegeneracy_deleteVerts_le G acc).trans
            (degenBound_eq_graphDegeneracy G ▸ hd)
        obtain ⟨_, hLlen, hLmem, _⟩ := (findBicliqueFixed_spec hi hj hn' hd').1 L hfb
        have hltL : c < L.length := hLlen.symm ▸ hc_lt
        have hv_mem : L.getD c 0 ∈ (deleteVerts G acc).vertices := by
          rw [List.getD_eq_getElem _ _ hltL]
          exact hLmem _ (List.getElem_mem hltL)
        dsimp only
        split_ifs with hmem
        · exact ⟨hacc_nd, hacc_mem, Nat.le_succ _⟩
        · have hv_not : L.getD c 0 ∉ acc :=
            fun h => hmem (List.any_eq_true.mpr ⟨_, h, by simp⟩)
          refine ⟨List.nodup_cons.mpr ⟨hv_not, hacc_nd⟩, fun v hv => ?_, by simp⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact (mem_deleteVerts_vertices.mp hv_mem).1
          · exact hacc_mem v hv'
    obtain ⟨h1, h2, h3⟩ := ih _ hstep_ok.1 hstep_ok.2.1
      (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    refine ⟨h1, h2, ?_⟩
    simp only [List.length_cons]
    omega

/-- Exact soundness and completeness of the hitting-set branching tree `hsFollow`. -/
theorem hsFollow_spec {G : Graph} {i j n d k : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j)
    (hn : G.distinctVertices.length ≤ n) (hd : degenBound G (degenOrder G) ≤ d) :
    (∃ digits : List ℕ, digits.length = k ∧ (∀ c ∈ digits, c < i + j) ∧
      hsFollow G i j n d digits = true) ↔ HasBFVDSolution G.induced i j k := by
  have hj : 1 ≤ j := hi.trans hij
  constructor
  · rintro ⟨digits, hlen, hlt, hok⟩
    obtain ⟨hDnd, hDmem, hDlen⟩ :=
      hsBranchApply_foldl_inv hi hj hn hd digits [] List.nodup_nil (fun _ h => by cases h) hlt
    set D := digits.foldl (hsBranchApply G i j n d) []
    have hn' : (deleteVerts G D).distinctVertices.length ≤ n :=
      (length_distinctVertices_deleteVerts_le G D).trans hn
    have hd' : degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)) ≤ d := by
      rw [degenBound_eq_graphDegeneracy]
      exact (graphDegeneracy_deleteVerts_le G D).trans (degenBound_eq_graphDegeneracy G ▸ hd)
    have hnone : findBicliqueFixed (deleteVerts G D) i j n d = none := by
      have : (findBicliqueFixed (deleteVerts G D) i j n d).isNone = true := hok
      exact Option.isNone_iff_eq_none.mp this
    rw [hasBFVDSolution_induced_iff_exists_list]
    exact ⟨D, hDnd, hDmem, by simpa [hlen] using hDlen,
      (findBicliqueFixed_spec hi hj hn' hd').2.mp hnone⟩
  · intro hsol
    rw [hasBFVDSolution_induced_iff_exists_list] at hsol
    obtain ⟨Dstar, hDstar_nd, hDstar_mem, hDstar_len, hDstar_free⟩ := hsol
    have htree : ∀ (m : ℕ) (D : List ℕ),
        D.Nodup → (∀ v ∈ D, v ∈ Dstar) → Dstar.length ≤ D.length + m →
        ∃ ds : List ℕ, ds.length = m ∧ (∀ c ∈ ds, c < i + j) ∧
          (findBicliqueFixed (deleteVerts G (ds.foldl (hsBranchApply G i j n d) D))
            i j n d).isNone = true := by
      intro m
      induction m with
      | zero =>
        intro D hDnd hDsub hlen_le
        refine ⟨[], rfl, (fun _ h => by cases h), ?_⟩
        dsimp only [List.foldl_nil]
        have hn' : (deleteVerts G D).distinctVertices.length ≤ n :=
          (length_distinctVertices_deleteVerts_le G D).trans hn
        have hd' : degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)) ≤ d := by
          rw [degenBound_eq_graphDegeneracy]
          exact (graphDegeneracy_deleteVerts_le G D).trans (degenBound_eq_graphDegeneracy G ▸ hd)
        rw [Option.isNone_iff_eq_none, (findBicliqueFixed_spec hi hj hn' hd').2]
        classical
        have hfin_eq : D.toFinset = Dstar.toFinset := by
          refine Finset.eq_of_subset_of_card_le
            (fun v hv => List.mem_toFinset.mpr (hDsub v (List.mem_toFinset.mp hv))) ?_
          rw [List.toFinset_card_of_nodup hDnd, List.toFinset_card_of_nodup hDstar_nd]
          omega
        have hmem_iff : ∀ v, v ∈ D ↔ v ∈ Dstar := fun v => by
          rw [← List.mem_toFinset, hfin_eq, List.mem_toFinset]
        have hfree : IsBicliqueFree (deleteVerts G D).induced i j := by
          rw [isBicliqueFree_deleteVerts_iff] at hDstar_free ⊢
          have hset : (Finset.univ.filter (fun v : { u // u ∈ G.vertices } => v.1 ∈ D)) =
              Finset.univ.filter (fun v : { u // u ∈ G.vertices } => v.1 ∈ Dstar) := by
            ext v; simp [hmem_iff]
          rwa [hset]
        exact hfree
      | succ m ih =>
        intro D hDnd hDsub hlen_le
        have hn' : (deleteVerts G D).distinctVertices.length ≤ n :=
          (length_distinctVertices_deleteVerts_le G D).trans hn
        have hd' : degenBound (deleteVerts G D) (degenOrder (deleteVerts G D)) ≤ d := by
          rw [degenBound_eq_graphDegeneracy]
          exact (graphDegeneracy_deleteVerts_le G D).trans (degenBound_eq_graphDegeneracy G ▸ hd)
        cases hfb : findBicliqueFixed (deleteVerts G D) i j n d with
        | none =>
          have hnoop : ∀ r, (List.replicate r 0).foldl (hsBranchApply G i j n d) D = D := by
            intro r
            induction r with
            | zero => rfl
            | succ r ihr =>
              rw [List.replicate_succ, List.foldl_cons]
              have h1 : hsBranchApply G i j n d D 0 = D := by simp [hsBranchApply, hfb]
              rw [h1, ihr]
          refine ⟨List.replicate (m + 1) 0, List.length_replicate, fun c hc => by
            rw [(List.mem_replicate.mp hc).2]; omega, ?_⟩
          rw [hnoop, hfb]; rfl
        | some L =>
          obtain ⟨_, hLlen, hLmem, S, T, hST, hST_iff⟩ :=
            (findBicliqueFixed_spec hi hj hn' hd').1 L hfb
          -- `Dstar` must intersect `S ∪ T` since `deleteVerts G Dstar` is biclique-free
          have hhit : ∃ v ∈ L, v ∈ Dstar := by
            by_contra hno
            push Not at hno
            have hS_surv : ∀ x ∈ S, x.1 ∈ (deleteVerts G Dstar).vertices := fun x hx =>
              mem_deleteVerts_vertices.mpr ⟨(mem_deleteVerts_vertices.mp x.2).1,
                hno x.1 ((hST_iff x).mp (Finset.mem_union_left T hx))⟩
            have hT_surv : ∀ x ∈ T, x.1 ∈ (deleteVerts G Dstar).vertices := fun x hx =>
              mem_deleteVerts_vertices.mpr ⟨(mem_deleteVerts_vertices.mp x.2).1,
                hno x.1 ((hST_iff x).mp (Finset.mem_union_right S hx))⟩
            classical
            let S' : Finset { u // u ∈ (deleteVerts G Dstar).vertices } :=
              S.attach.image (fun x => ⟨x.1.1, hS_surv x.1 x.2⟩)
            let T' : Finset { u // u ∈ (deleteVerts G Dstar).vertices } :=
              T.attach.image (fun x => ⟨x.1.1, hT_surv x.1 x.2⟩)
            obtain ⟨hdisj, hScard, hTcard, hadjST⟩ := isBiclique_iff.mp hST
            have hinjS : Function.Injective
                (fun x : { y // y ∈ S } => (⟨x.1.1, hS_surv x.1 x.2⟩ :
                  { u // u ∈ (deleteVerts G Dstar).vertices })) := fun a b h => by
              have hval : a.1.1 = b.1.1 :=
                congrArg (Subtype.val : { u // u ∈ (deleteVerts G Dstar).vertices } → ℕ) h
              exact Subtype.ext (Subtype.ext hval)
            have hinjT : Function.Injective
                (fun x : { y // y ∈ T } => (⟨x.1.1, hT_surv x.1 x.2⟩ :
                  { u // u ∈ (deleteVerts G Dstar).vertices })) := fun a b h => by
              have hval : a.1.1 = b.1.1 :=
                congrArg (Subtype.val : { u // u ∈ (deleteVerts G Dstar).vertices } → ℕ) h
              exact Subtype.ext (Subtype.ext hval)
            have hST' : IsBiclique (deleteVerts G Dstar).induced i j S' T' := by
              rw [isBiclique_iff]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [Finset.disjoint_left]
                intro x hxS hxT
                obtain ⟨⟨s, hs⟩, _, hxs⟩ := Finset.mem_image.mp hxS
                obtain ⟨⟨t, ht⟩, _, hxt⟩ := Finset.mem_image.mp hxT
                have hst : s = t := Subtype.ext
                  (congrArg (Subtype.val : { u // u ∈ (deleteVerts G Dstar).vertices } → ℕ)
                    (hxs.trans hxt.symm))
                exact Finset.disjoint_left.mp hdisj hs (hst ▸ ht)
              · rw [Finset.card_image_of_injective _ hinjS, Finset.card_attach, hScard]
              · rw [Finset.card_image_of_injective _ hinjT, Finset.card_attach, hTcard]
              · intro x hxS y hyT
                obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hxS
                obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hyT
                rw [deleteVerts_induced_adj_iff]
                exact (deleteVerts_induced_adj_iff G D s t).mp (hadjST s hs t ht)
            exact (isBicliqueFree_iff.mp hDstar_free) (hasBiclique_iff.mpr ⟨S', T', hST'⟩)
          obtain ⟨v, hvL, hvStar⟩ := hhit
          have hvNotD : v ∉ D := (mem_deleteVerts_vertices.mp (hLmem v hvL)).2
          let c := L.idxOf v
          have hc_lt_L : c < L.length := List.idxOf_lt_length_of_mem hvL
          have hc_lt : c < i + j := hLlen ▸ hc_lt_L
          have hget : L.getD c 0 = v := by
            rw [List.getD_eq_getElem _ _ hc_lt_L]
            exact List.getElem_idxOf hc_lt_L
          have hstep_eq : hsBranchApply G i j n d D c = v :: D := by
            unfold hsBranchApply
            rw [hfb]
            dsimp only
            rw [hget]
            have hfalse : D.any (· == v) = false := by
              rw [List.any_eq_false]
              intro w hw hweq
              exact hvNotD ((beq_iff_eq.mp hweq) ▸ hw)
            simp [hfalse]
          obtain ⟨ds, hds_len, hds_lt, hds_ok⟩ := ih (v :: D)
            (List.nodup_cons.mpr ⟨hvNotD, hDnd⟩)
            (fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hvStar
              · exact hDsub w hw')
            (by simp only [List.length_cons]; omega)
          refine ⟨c :: ds, by simp [hds_len], fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hc_lt
            · exact hds_lt x hx'
          · simp only [List.foldl_cons, hstep_eq, hds_ok]
    obtain ⟨ds, hlen, hlt, hok⟩ := htree k [] List.nodup_nil (fun _ h => by cases h) (by simpa)
    exact ⟨ds, hlen, hlt, hok⟩

/-! ### Flat single-loop machine for Proposition 4 -/

/-- State type of the flat single-loop hitting-set machine:
`((digits, idx, D), ((scanTick, scanR), (scanMask, bicAcc, found)))`. -/
abbrev HSState := (List ℕ × ℕ × List ℕ) × ((ℕ × ℕ) × (ℕ × Option (List ℕ) × Bool))

/-- One step of the flat single-loop hitting-set solver. -/
def hsStep (G : Graph) (i j base pow2d scanLim : ℕ) (st : HSState) : HSState :=
  let digits := st.1.1
  let idx := st.1.2.1
  let D := st.1.2.2
  let scanTick := st.2.1.1
  let scanR := st.2.1.2
  let scanMask := st.2.2.1
  let bicAcc := st.2.2.2.1
  let found := st.2.2.2.2
  if scanTick < scanLim then
    let curG := deleteVerts G D
    let ord := degenOrder curG
    let nextScan := hsScanStep curG ord i j pow2d (scanR, scanMask, bicAcc)
    ((digits, idx, D), ((scanTick + 1, nextScan.1), (nextScan.2.1, nextScan.2.2, found)))
  else if idx < digits.length then
    let D' := match bicAcc with
      | none => D
      | some L =>
        let v := L.getD (digits.getD idx 0) 0
        if D.any (· == v) then D else v :: D
    ((digits, idx + 1, D'), ((0, 0), (0, none, found)))
  else
    ((nextOdometer base digits, 0, []), ((0, 0), (0, none, found || bicAcc.isNone)))

/-- Exact 3-level odometer invariant for `hsStep` across `t` ticks. -/
theorem hsStep_spec (G : Graph) (i j base n d k : ℕ) (t : ℕ) :
    let scanLim := n * 2 ^ d
    let block := scanLim + 1
    let phase := (k + 1) * block
    let st := (hsStep G i j base (2 ^ d) scanLim)^[t]
      ((List.replicate k 0, 0, []), ((0, 0), (0, none, false)))
    let q := t / phase
    let rem := t % phase
    let idx := rem / block
    let tick := rem % block
    let digs := (nextOdometer base)^[q] (List.replicate k 0)
    let curD := (digs.take idx).foldl (hsBranchApply G i j n d) []
    let curScan := (hsScanStep (deleteVerts G curD) (degenOrder (deleteVerts G curD))
      i j (2 ^ d))^[tick] (0, 0, none)
    st.1.1 = digs ∧
    st.1.2.1 = idx ∧
    st.1.2.2 = curD ∧
    st.2.1.1 = tick ∧
    st.2.1.2 = curScan.1 ∧
    st.2.2.1 = curScan.2.1 ∧
    st.2.2.2.1 = curScan.2.2 ∧
    (st.2.2.2.2 = true ↔ ∃ q' < q,
      hsFollow G i j n d ((nextOdometer base)^[q'] (List.replicate k 0)) = true) := by
  set scanLim := n * 2 ^ d
  set block := scanLim + 1
  set phase := (k + 1) * block
  have hblock : 0 < block := Nat.succ_pos _
  have hphase : 0 < phase := Nat.mul_pos (Nat.succ_pos k) hblock
  induction t with
  | zero =>
    simp
  | succ t ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    obtain ⟨hdig, hidx, hD, htick, hsr, hsm, hacc, hfound⟩ := ih
    set st := (hsStep G i j base (2 ^ d) scanLim)^[t]
      ((List.replicate k 0, 0, []), ((0, 0), (0, none, false)))
    set q := t / phase
    set rem := t % phase
    set idx := rem / block
    set tick := rem % block
    set digs := (nextOdometer base)^[q] (List.replicate k 0)
    have hdig_len : digs.length = k := by
      simpa [digs] using length_iterate_nextOdometer base q (List.replicate k 0)
    have hrem_lt : rem < phase := Nat.mod_lt t hphase
    have hidx_le : idx ≤ k := by
      have : idx < k + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
      omega
    have htick_lt : tick < block := Nat.mod_lt rem hblock
    have ht_eq : t = phase * q + rem := (Nat.div_add_mod t phase).symm
    have hrem_eq : rem = block * idx + tick := (Nat.div_add_mod rem block).symm
    dsimp only [hsStep]
    rw [hdig, hidx, hD, htick, hsr, hsm, hacc]
    by_cases ht_scan : tick < scanLim
    · -- Case 1: still scanning current graph
      simp only [ht_scan, ↓reduceIte]
      have htick1_lt : tick + 1 < block := by omega
      have hrem1_lt : rem + 1 < phase := by
        have h1 : block * idx + block ≤ (k + 1) * block := by
          have := Nat.mul_le_mul_right block (show idx + 1 ≤ k + 1 by omega)
          linarith
        dsimp only [phase]
        linarith
      have hq1 : (t + 1) / phase = q := by
        have hdecomp : t + 1 = (rem + 1) + phase * q := by omega
        rw [hdecomp, Nat.add_mul_div_left _ _ hphase, Nat.div_eq_of_lt hrem1_lt, Nat.zero_add]
      have hrem1 : (t + 1) % phase = rem + 1 := by
        have hdecomp : t + 1 = (rem + 1) + phase * q := by omega
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem1_lt]
      have hidx1 : (rem + 1) / block = idx := by
        have hdecomp : rem + 1 = (tick + 1) + block * idx := by omega
        rw [hdecomp, Nat.add_mul_div_left _ _ hblock, Nat.div_eq_of_lt htick1_lt, Nat.zero_add]
      have htick1 : (rem + 1) % block = tick + 1 := by
        have hdecomp : rem + 1 = (tick + 1) + block * idx := by omega
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htick1_lt]
      refine ⟨by rw [hq1], by rw [hrem1, hidx1], by rw [hq1, hrem1, hidx1],
        by rw [hrem1, htick1], ?_, ?_, ?_, by rw [hq1]; exact hfound⟩
      · rw [hq1, hrem1, hidx1, htick1, Function.iterate_succ_apply']
      · rw [hq1, hrem1, hidx1, htick1, Function.iterate_succ_apply']
      · rw [hq1, hrem1, hidx1, htick1, Function.iterate_succ_apply']
    · have htick_eq : tick = scanLim := by omega
      simp only [ht_scan, ↓reduceIte, hdig_len]
      by_cases hidx_lt : idx < k
      · -- Case 2: finished scanning at level `idx < k`, advance `idx` and update `D`
        simp only [hidx_lt, ↓reduceIte]
        have hrem1_eq : rem + 1 = (idx + 1) * block := by
          have : rem + 1 = block * idx + block := by omega
          linarith
        have hrem1_lt : rem + 1 < phase := by
          rw [hrem1_eq]
          exact Nat.mul_lt_mul_of_pos_right (by omega) hblock
        have hq1 : (t + 1) / phase = q := by
          have hdecomp : t + 1 = (rem + 1) + phase * q := by omega
          rw [hdecomp, Nat.add_mul_div_left _ _ hphase, Nat.div_eq_of_lt hrem1_lt, Nat.zero_add]
        have hrem1 : (t + 1) % phase = rem + 1 := by
          have hdecomp : t + 1 = (rem + 1) + phase * q := by omega
          rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem1_lt]
        have hidx1 : (rem + 1) / block = idx + 1 := by
          rw [hrem1_eq, Nat.mul_div_cancel _ hblock]
        have htick1 : (rem + 1) % block = 0 := by
          rw [hrem1_eq, Nat.mul_mod_left]
        have hD_next :
            (match ((hsScanStep (deleteVerts G ((digs.take idx).foldl (hsBranchApply G i j n d) []))
                (degenOrder (deleteVerts G ((digs.take idx).foldl (hsBranchApply G i j n d) [])))
                i j (2 ^ d))^[tick] (0, 0, none)).2.2 with
              | none => (digs.take idx).foldl (hsBranchApply G i j n d) []
              | some L =>
                let v := L.getD (digs.getD idx 0) 0
                if ((digs.take idx).foldl (hsBranchApply G i j n d) []).any (· == v) then
                  (digs.take idx).foldl (hsBranchApply G i j n d) []
                else v :: (digs.take idx).foldl (hsBranchApply G i j n d) []) =
            (digs.take (idx + 1)).foldl (hsBranchApply G i j n d) [] := by
          have hidx_dig : idx < digs.length := hdig_len.symm ▸ hidx_lt
          have htake : digs.take (idx + 1) = digs.take idx ++ [digs.getD idx 0] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hidx_dig, Option.toList_some,
              List.getD_eq_getElem _ _ hidx_dig]
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [htick_eq]
          rfl
        refine ⟨by rw [hq1], by rw [hrem1, hidx1], by rw [hq1, hrem1, hidx1]; exact hD_next,
          by rw [hrem1, htick1], by rw [hrem1, htick1]; rfl, by rw [hrem1, htick1]; rfl,
          by rw [hrem1, htick1]; rfl, by rw [hq1]; exact hfound⟩
      · -- Case 3: finished final check at `idx = k`, advance odometer `digits` and update `found`
        have hidx_eq : idx = k := by omega
        simp only [hidx_lt, ↓reduceIte]
        have ht1_eq : t + 1 = (q + 1) * phase := by
          have hrem1 : rem + 1 = phase := by
            have h1 : rem + 1 = block * k + block := by rw [hrem_eq, hidx_eq, htick_eq]; omega
            dsimp only [phase]; linarith
          linarith
        have hq1 : (t + 1) / phase = q + 1 := by rw [ht1_eq, Nat.mul_div_cancel _ hphase]
        have hrem1 : (t + 1) % phase = 0 := by rw [ht1_eq, Nat.mul_mod_left]
        have htake_all : digs.take idx = digs := by
          rw [hidx_eq, List.take_of_length_le (by omega)]
        refine ⟨by rw [hq1, Function.iterate_succ_apply'], by rw [hrem1]; simp,
          by rw [hrem1]; simp, by rw [hrem1]; simp, by rw [hrem1]; simp,
          by rw [hrem1]; simp, by rw [hrem1]; simp, ?_⟩
        rw [hq1, Bool.or_eq_true, hfound, htake_all, htick_eq]
        change (∃ q' < q,
            hsFollow G i j n d ((nextOdometer base)^[q'] (List.replicate k 0)) = true) ∨
            hsFollow G i j n d digs = true ↔
          ∃ q' < q + 1,
            hsFollow G i j n d ((nextOdometer base)^[q'] (List.replicate k 0)) = true
        constructor
        · rintro (⟨q', hq', hok⟩ | hok)
          · exact ⟨q', Nat.lt_succ_of_lt hq', hok⟩
          · exact ⟨q, Nat.lt_succ_self q, hok⟩
        · rintro ⟨q', hq', hok⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with h1 | rfl
          · exact Or.inl ⟨q', h1, hok⟩
          · exact Or.inr hok

/-! ### Polynomial-time certificates for `hsBicliqueStep`, `hsScanStep`, and `hsStep` -/

/-- `hsBicliqueStep` is polynomial-time computable (with `i, j` in unary). -/
theorem computableInPolyTime_hsBicliqueStep :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ × Option (List ℕ)) =>
        hsBicliqueStep p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList encNat) (encPair (encList encNat) (encOption (encList encNat)))))
      (encOption (encList encNat)) := by
  let encIn := encPair (encPair encUnary encUnary)
    (encPair (encList encNat) (encPair (encList encNat) (encOption (encList encNat))))
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.1.1) encIn encUnary :=
    ((fst encUnary encUnary).comp (fst _ _)).of_enc_eq fun _ => rfl
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.1.2) encIn encUnary :=
    ((snd encUnary encUnary).comp (fst _ _)).of_enc_eq fun _ => rfl
  have hA : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.1) encIn (encList encNat) :=
    ((fst (encList encNat) _).comp (snd _ _)).of_enc_eq fun _ => rfl
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.1) encIn (encList encNat) :=
    ((fst (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))).of_enc_eq
      fun _ => rfl
  have hacc : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.2)
      encIn (encOption (encList encNat)) :=
    ((snd (encList encNat) _).comp ((snd (encList encNat) _).comp (snd _ _))).of_enc_eq
      fun _ => rfl
  have hAlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.1.length) encIn encUnary :=
    ((length_list encNat).comp hA).of_enc_eq fun _ => rfl
  have hBlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.2.1.length) encIn encUnary :=
    ((length_list encNat).comp hB).of_enc_eq fun _ => rfl
  have hc1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => p.2.1.length == p.1.1 && decide (p.1.2 ≤ p.2.2.1.length))
      encIn encBool :=
    (bool_and.comp ((unary_beq hAlen hi).prod (unary_le.comp (hj.prod hBlen)))).of_enc_eq
      fun _ => rfl
  have hc2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => p.2.1.length == p.1.2 && decide (p.1.1 ≤ p.2.2.1.length))
      encIn encBool :=
    (bool_and.comp ((unary_beq hAlen hj).prod (unary_le.comp (hi.prod hBlen)))).of_enc_eq
      fun _ => rfl
  have hb1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => some (p.2.1 ++ p.2.2.1.take p.1.2))
      encIn (encOption (encList encNat)) :=
    ((optionSome (encList encNat)).comp
      ((listAppend encNat).comp (hA.prod (listTakeWithInput hB hj)))).of_enc_eq fun _ => rfl
  have hb2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => some (p.2.2.1.take p.1.1 ++ p.2.1))
      encIn (encOption (encList encNat)) :=
    ((optionSome (encList encNat)).comp
      ((listAppend encNat).comp ((listTakeWithInput hB hi).prod hA))).of_enc_eq fun _ => rfl
  have hnone : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × (List ℕ × List ℕ × Option (List ℕ)) => (none : Option (List ℕ)))
      encIn (encOption (encList encNat)) := const none
  exact (ComputableInPolyTime.ite (optionIsSome hacc) hacc
    (ComputableInPolyTime.ite hc1 hb1
      (ComputableInPolyTime.ite hc2 hb2 hnone))).of_enc_eq fun p => by
    dsimp only [Function.comp_apply, hsBicliqueStep]
    cases p.2.2.2 <;> rfl

/-- `hsScanStep` is polynomial-time computable (with `i, j, r` in unary and `pow2d, mask` in
binary). -/
theorem computableInPolyTime_hsScanStep :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × Option (List ℕ)) =>
        hsScanStep p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat))
          (encPair encUnary (encPair encUnary encNat)))
        (encPair encUnary (encPair encNat (encOption (encList encNat)))))
      (encPair encUnary (encPair encNat (encOption (encList encNat)))) := by
  let encP := encPair (encPair encGraph (encList encNat))
    (encPair encUnary (encPair encUnary encNat))
  let encS := encPair encUnary (encPair encNat (encOption (encList encNat)))
  let encIn := encPair encP encS
  have hG : ComputableInPolyTime (fun p : _ × _ => p.1.1.1) encIn encGraph :=
    ((fst encGraph _).comp ((fst _ _).comp (fst encP encS))).of_enc_eq fun _ => rfl
  have hord : ComputableInPolyTime (fun p : _ × _ => p.1.1.2) encIn (encList encNat) :=
    ((snd encGraph _).comp ((fst _ _).comp (fst encP encS))).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime (fun p : _ × _ => p.1.2.1) encIn encUnary :=
    ((fst encUnary _).comp ((snd _ _).comp (fst encP encS))).of_enc_eq fun _ => rfl
  have hj : ComputableInPolyTime (fun p : _ × _ => p.1.2.2.1) encIn encUnary :=
    ((fst encUnary encNat).comp ((snd encUnary _).comp ((snd _ _).comp (fst encP encS)))).of_enc_eq
      fun _ => rfl
  have hpow : ComputableInPolyTime (fun p : _ × _ => p.1.2.2.2) encIn encNat :=
    ((snd encUnary encNat).comp ((snd encUnary _).comp ((snd _ _).comp (fst encP encS)))).of_enc_eq
      fun _ => rfl
  have hr : ComputableInPolyTime (fun p : _ × _ => p.2.1) encIn encUnary :=
    ((fst encUnary _).comp (snd encP encS)).of_enc_eq fun _ => rfl
  have hmask : ComputableInPolyTime (fun p : _ × _ => p.2.2.1) encIn encNat :=
    ((fst encNat _).comp ((snd encUnary _).comp (snd encP encS))).of_enc_eq fun _ => rfl
  have hacc : ComputableInPolyTime (fun p : _ × _ => p.2.2.2)
      encIn (encOption (encList encNat)) :=
    ((snd encNat _).comp ((snd encUnary _).comp (snd encP encS))).of_enc_eq fun _ => rfl
  have hlat : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × Option (List ℕ)) =>
        laterNeighbors p.1.1.1 p.1.1.2 p.2.1)
      encIn (encList encNat) :=
    (computableInPolyTime_laterNeighbors.comp ((hG.prod hord).prod hr)).of_enc_eq fun _ => rfl
  have hA : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × Option (List ℕ)) =>
        subsetByMask (laterNeighbors p.1.1.1 p.1.1.2 p.2.1) p.2.2.1)
      encIn (encList encNat) :=
    (computableInPolyTime_subsetByMask.comp (hlat.prod hmask)).of_enc_eq fun _ => rfl
  have hB : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × Option (List ℕ)) =>
        commonNeighbors p.1.1.1 (subsetByMask (laterNeighbors p.1.1.1 p.1.1.2 p.2.1) p.2.2.1))
      encIn (encList encNat) :=
    (computableInPolyTime_commonNeighbors.comp (hG.prod hA)).of_enc_eq fun _ => rfl
  have hacc' : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × Option (List ℕ)) =>
        hsBicliqueStep p.1.2.1 p.1.2.2.1
          (subsetByMask (laterNeighbors p.1.1.1 p.1.1.2 p.2.1) p.2.2.1)
          (commonNeighbors p.1.1.1 (subsetByMask (laterNeighbors p.1.1.1 p.1.1.2 p.2.1) p.2.2.1))
          p.2.2.2)
      encIn (encOption (encList encNat)) :=
    (computableInPolyTime_hsBicliqueStep.comp
      ((hi.prod hj).prod (hA.prod (hB.prod hacc)))).of_enc_eq fun _ => rfl
  have hm1 : ComputableInPolyTime (fun p : _ × _ => p.2.2.1 + 1) encIn encNat :=
    (binary_add.comp (hmask.prod (const (encOut := encNat) 1))).of_enc_eq fun _ => rfl
  have hr1 : ComputableInPolyTime (fun p : _ × _ => p.2.1 + 1) encIn encUnary :=
    (unary_succ.comp hr).of_enc_eq fun _ => rfl
  have hlt : ComputableInPolyTime (fun p : _ × _ => decide (p.2.2.1 + 1 < p.1.2.2.2))
      encIn encBool := (binary_lt.comp (hm1.prod hpow)).of_enc_eq fun _ => rfl
  have hbr1 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × Option (List ℕ)) =>
        (p.2.1, p.2.2.1 + 1,
          hsBicliqueStep p.1.2.1 p.1.2.2.1
            (subsetByMask (laterNeighbors p.1.1.1 p.1.1.2 p.2.1) p.2.2.1)
            (commonNeighbors p.1.1.1 (subsetByMask (laterNeighbors p.1.1.1 p.1.1.2 p.2.1) p.2.2.1))
            p.2.2.2))
      encIn encS := (hr.prod (hm1.prod hacc')).of_enc_eq fun _ => rfl
  have hbr2 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × Option (List ℕ)) =>
        (p.2.1 + 1, 0,
          hsBicliqueStep p.1.2.1 p.1.2.2.1
            (subsetByMask (laterNeighbors p.1.1.1 p.1.1.2 p.2.1) p.2.2.1)
            (commonNeighbors p.1.1.1 (subsetByMask (laterNeighbors p.1.1.1 p.1.1.2 p.2.1) p.2.2.1))
            p.2.2.2))
      encIn encS := (hr1.prod ((const (encOut := encNat) 0).prod hacc')).of_enc_eq fun _ => rfl
  unfold hsScanStep
  exact (ComputableInPolyTime.ite hlt hbr1 hbr2).of_enc_eq fun _ => by
    simp only [decide_eq_true_eq, encS]

/-- `hsStep` is polynomial-time computable. -/
theorem computableInPolyTime_hsStep :
    ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState =>
        hsStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair (encPair encGraph (encPair encUnary encUnary))
          (encPair encNat (encPair encNat encNat)))
        (encPair (encPair (encList encNat) (encPair encUnary (encList encNat)))
          (encPair (encPair encNat encUnary)
            (encPair encNat (encPair (encOption (encList encNat)) encBool)))))
      (encPair (encPair (encList encNat) (encPair encUnary (encList encNat)))
        (encPair (encPair encNat encUnary)
          (encPair encNat (encPair (encOption (encList encNat)) encBool)))) := by
  let encP := encPair (encPair encGraph (encPair encUnary encUnary))
    (encPair encNat (encPair encNat encNat))
  let encS := encPair (encPair (encList encNat) (encPair encUnary (encList encNat)))
    (encPair (encPair encNat encUnary)
      (encPair encNat (encPair (encOption (encList encNat)) encBool)))
  let encIn := encPair encP encS
  have hG : ComputableInPolyTime (fun p : _ × HSState => p.1.1.1) encIn encGraph :=
    ((fst encGraph _).comp ((fst _ _).comp (fst encP encS))).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime (fun p : _ × HSState => p.1.1.2.1) encIn encUnary :=
    ((fst encUnary encUnary).comp ((snd encGraph _).comp
      ((fst _ _).comp (fst encP encS)))).of_enc_eq fun _ => rfl
  have hj : ComputableInPolyTime (fun p : _ × HSState => p.1.1.2.2) encIn encUnary :=
    ((snd encUnary encUnary).comp ((snd encGraph _).comp
      ((fst _ _).comp (fst encP encS)))).of_enc_eq fun _ => rfl
  have hbase : ComputableInPolyTime (fun p : _ × HSState => p.1.2.1) encIn encNat :=
    ((fst encNat _).comp ((snd _ _).comp (fst encP encS))).of_enc_eq fun _ => rfl
  have hpow : ComputableInPolyTime (fun p : _ × HSState => p.1.2.2.1) encIn encNat :=
    ((fst encNat encNat).comp ((snd encNat _).comp ((snd _ _).comp (fst encP encS)))).of_enc_eq
      fun _ => rfl
  have hlim : ComputableInPolyTime (fun p : _ × HSState => p.1.2.2.2) encIn encNat :=
    ((snd encNat encNat).comp ((snd encNat _).comp ((snd _ _).comp (fst encP encS)))).of_enc_eq
      fun _ => rfl
  have hdig : ComputableInPolyTime (fun p : _ × HSState => p.2.1.1) encIn (encList encNat) :=
    ((fst (encList encNat) _).comp ((fst _ _).comp (snd encP encS))).of_enc_eq fun _ => rfl
  have hidx : ComputableInPolyTime (fun p : _ × HSState => p.2.1.2.1) encIn encUnary :=
    ((fst encUnary _).comp ((snd (encList encNat) _).comp
      ((fst _ _).comp (snd encP encS)))).of_enc_eq fun _ => rfl
  have hD : ComputableInPolyTime (fun p : _ × HSState => p.2.1.2.2) encIn (encList encNat) :=
    ((snd encUnary _).comp ((snd (encList encNat) _).comp
      ((fst _ _).comp (snd encP encS)))).of_enc_eq fun _ => rfl
  have htick : ComputableInPolyTime (fun p : _ × HSState => p.2.2.1.1) encIn encNat :=
    ((fst encNat encUnary).comp ((fst _ _).comp ((snd _ _).comp (snd encP encS)))).of_enc_eq
      fun _ => rfl
  have hsr : ComputableInPolyTime (fun p : _ × HSState => p.2.2.1.2) encIn encUnary :=
    ((snd encNat encUnary).comp ((fst _ _).comp ((snd _ _).comp (snd encP encS)))).of_enc_eq
      fun _ => rfl
  have hsm : ComputableInPolyTime (fun p : _ × HSState => p.2.2.2.1) encIn encNat :=
    ((fst encNat _).comp ((snd _ _).comp ((snd _ _).comp (snd encP encS)))).of_enc_eq fun _ => rfl
  have hacc : ComputableInPolyTime (fun p : _ × HSState => p.2.2.2.2.1)
      encIn (encOption (encList encNat)) :=
    ((fst (encOption (encList encNat)) encBool).comp
      ((snd encNat _).comp ((snd _ _).comp ((snd _ _).comp (snd encP encS))))).of_enc_eq
      fun _ => rfl
  have hfound : ComputableInPolyTime (fun p : _ × HSState => p.2.2.2.2.2) encIn encBool :=
    ((snd (encOption (encList encNat)) encBool).comp
      ((snd encNat _).comp ((snd _ _).comp ((snd _ _).comp (snd encP encS))))).of_enc_eq
      fun _ => rfl
  -- Branch 1: scan step
  have hcurG : ComputableInPolyTime (fun p : _ × HSState => deleteVerts p.1.1.1 p.2.1.2.2)
      encIn encGraph := (computableInPolyTime_deleteVerts.comp (hG.prod hD)).of_enc_eq fun _ => rfl
  have hord : ComputableInPolyTime
      (fun p : _ × HSState => degenOrder (deleteVerts p.1.1.1 p.2.1.2.2))
      encIn (encList encNat) :=
    (computableInPolyTime_degenOrder.comp hcurG).of_enc_eq fun _ => rfl
  have hnextScan : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState =>
        hsScanStep (deleteVerts p.1.1.1 p.2.1.2.2) (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2))
          p.1.1.2.1 p.1.1.2.2 p.1.2.2.1 (p.2.2.1.2, p.2.2.2.1, p.2.2.2.2.1))
      encIn (encPair encUnary (encPair encNat (encOption (encList encNat)))) :=
    (computableInPolyTime_hsScanStep.comp
      (((hcurG.prod hord).prod (hi.prod (hj.prod hpow))).prod
        (hsr.prod (hsm.prod hacc)))).of_enc_eq fun _ => rfl
  have htick1 : ComputableInPolyTime (fun p : _ × HSState => p.2.2.1.1 + 1) encIn encNat :=
    (binary_add.comp (htick.prod (const (encOut := encNat) 1))).of_enc_eq fun _ => rfl
  have hns1 : ComputableInPolyTime (fun p : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState =>
      (hsScanStep (deleteVerts p.1.1.1 p.2.1.2.2) (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2))
        p.1.1.2.1 p.1.1.2.2 p.1.2.2.1 (p.2.2.1.2, p.2.2.2.1, p.2.2.2.2.1)).1)
      encIn encUnary := ((fst encUnary _).comp hnextScan).of_enc_eq fun _ => rfl
  have hns2 : ComputableInPolyTime (fun p : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState =>
      (hsScanStep (deleteVerts p.1.1.1 p.2.1.2.2) (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2))
        p.1.1.2.1 p.1.1.2.2 p.1.2.2.1 (p.2.2.1.2, p.2.2.2.1, p.2.2.2.2.1)).2.1)
      encIn encNat :=
    ((fst encNat _).comp ((snd encUnary _).comp hnextScan)).of_enc_eq fun _ => rfl
  have hns3 : ComputableInPolyTime (fun p : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState =>
      (hsScanStep (deleteVerts p.1.1.1 p.2.1.2.2) (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2))
        p.1.1.2.1 p.1.1.2.2 p.1.2.2.1 (p.2.2.1.2, p.2.2.2.1, p.2.2.2.2.1)).2.2)
      encIn (encOption (encList encNat)) :=
    ((snd encNat _).comp ((snd encUnary _).comp hnextScan)).of_enc_eq fun _ => rfl
  have hbr1 : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState =>
        let nextScan := hsScanStep (deleteVerts p.1.1.1 p.2.1.2.2)
          (degenOrder (deleteVerts p.1.1.1 p.2.1.2.2))
          p.1.1.2.1 p.1.1.2.2 p.1.2.2.1 (p.2.2.1.2, p.2.2.2.1, p.2.2.2.2.1)
        ((p.2.1.1, p.2.1.2.1, p.2.1.2.2),
          ((p.2.2.1.1 + 1, nextScan.1), (nextScan.2.1, nextScan.2.2, p.2.2.2.2.2))))
      encIn encS :=
    ((hdig.prod (hidx.prod hD)).prod
      ((htick1.prod hns1).prod (hns2.prod (hns3.prod hfound)))).of_enc_eq fun _ => rfl
  -- Branch 2: apply biclique vertex choice and advance `idx`
  have hLget : ComputableInPolyTime (fun p : _ × HSState => p.2.2.2.2.1.getD [])
      encIn (encList encNat) :=
    (optionGetDWithInput hacc (const (encOut := encList encNat) [])).of_enc_eq fun _ => rfl
  have hchoice : ComputableInPolyTime (fun p : _ × HSState => p.2.1.1.getD p.2.1.2.1 0)
      encIn encNat := (listGetDWithInput hdig hidx 0).of_enc_eq fun _ => rfl
  have hv : ComputableInPolyTime
      (fun p : _ × HSState => (p.2.2.2.2.1.getD []).getD (p.2.1.1.getD p.2.1.2.1 0) 0)
      encIn encNat := (listGetD_binary (0 : ℕ) hLget hchoice).of_enc_eq fun _ => rfl
  have hvinD : ComputableInPolyTime
      (fun p : _ × HSState =>
        p.2.1.2.2.any (· == (p.2.2.2.2.1.getD []).getD (p.2.1.1.getD p.2.1.2.1 0) 0))
      encIn encBool :=
    (anyWithInput (test := fun p x =>
      x == (p.2.2.2.2.1.getD []).getD (p.2.1.1.getD p.2.1.2.1 0) 0) hD
      (ComputableInPolyTime.beq (snd encIn encNat) (hv.comp (fst encIn encNat)))).of_enc_eq
      fun _ => rfl
  have hD_some : ComputableInPolyTime
      (fun p : _ × HSState =>
        let v := (p.2.2.2.2.1.getD []).getD (p.2.1.1.getD p.2.1.2.1 0) 0
        if p.2.1.2.2.any (· == v) then p.2.1.2.2 else v :: p.2.1.2.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.ite hvinD hD ((cons encNat).comp (hv.prod hD))).of_enc_eq fun _ => rfl
  have hD' : ComputableInPolyTime
      (fun p : _ × HSState =>
        match p.2.2.2.2.1 with
        | none => p.2.1.2.2
        | some L =>
          let v := L.getD (p.2.1.1.getD p.2.1.2.1 0) 0
          if p.2.1.2.2.any (· == v) then p.2.1.2.2 else v :: p.2.1.2.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.ite (optionIsSome hacc) hD_some hD).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      cases p.2.2.2.2.1 <;> rfl
  have hidx1 : ComputableInPolyTime (fun p : _ × HSState => p.2.1.2.1 + 1) encIn encUnary :=
    (unary_succ.comp hidx).of_enc_eq fun _ => rfl
  have hbr2 : ComputableInPolyTime
      (fun p : _ × HSState =>
        let D' := match p.2.2.2.2.1 with
          | none => p.2.1.2.2
          | some L =>
            let v := L.getD (p.2.1.1.getD p.2.1.2.1 0) 0
            if p.2.1.2.2.any (· == v) then p.2.1.2.2 else v :: p.2.1.2.2
        ((p.2.1.1, p.2.1.2.1 + 1, D'), ((0, 0), (0, none, p.2.2.2.2.2))))
      encIn encS :=
    ((hdig.prod (hidx1.prod hD')).prod
      (((const (encOut := encNat) 0).prod (const (encOut := encUnary) 0)).prod
        ((const (encOut := encNat) 0).prod
          ((const (encOut := encOption (encList encNat)) none).prod hfound)))).of_enc_eq
      fun _ => rfl
  -- Branch 3: advance odometer and record `found || bicAcc.isNone`
  have hisNone : ComputableInPolyTime (fun p : _ × HSState => p.2.2.2.2.1.isNone) encIn encBool :=
    (bool_not.comp (optionIsSome hacc)).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      cases p.2.2.2.2.1 <;> rfl
  have hbr3 : ComputableInPolyTime
      (fun p : _ × HSState =>
        ((nextOdometer p.1.2.1 p.2.1.1, 0, []),
          ((0, 0), (0, none, p.2.2.2.2.2 || p.2.2.2.2.1.isNone))))
      encIn encS :=
    (((computableInPolyTime_nextOdometer.comp (hbase.prod hdig)).prod
      ((const (encOut := encUnary) 0).prod (const (encOut := encList encNat) []))).prod
      (((const (encOut := encNat) 0).prod (const (encOut := encUnary) 0)).prod
        ((const (encOut := encNat) 0).prod
          ((const (encOut := encOption (encList encNat)) none).prod
            (bool_or.comp (hfound.prod hisNone)))))).of_enc_eq fun _ => rfl
  have hcond1 : ComputableInPolyTime (fun p : _ × HSState => decide (p.2.2.1.1 < p.1.2.2.2))
      encIn encBool := (binary_lt.comp (htick.prod hlim)).of_enc_eq fun _ => rfl
  have hcond2 : ComputableInPolyTime
      (fun p : _ × HSState => decide (p.2.1.2.1 < p.2.1.1.length)) encIn encBool :=
    (unary_lt.comp (hidx.prod ((length_list encNat).comp hdig))).of_enc_eq fun _ => rfl
  have hinner : ComputableInPolyTime
      (fun p : ((Graph × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × HSState =>
        if p.2.1.2.1 < p.2.1.1.length then
          let D' := match p.2.2.2.2.1 with
            | none => p.2.1.2.2
            | some L =>
              let v := L.getD (p.2.1.1.getD p.2.1.2.1 0) 0
              if p.2.1.2.2.any (· == v) then p.2.1.2.2 else v :: p.2.1.2.2
          ((p.2.1.1, p.2.1.2.1 + 1, D'), ((0, 0), (0, none, p.2.2.2.2.2)))
        else
          ((nextOdometer p.1.2.1 p.2.1.1, 0, []),
            ((0, 0), (0, none, p.2.2.2.2.2 || p.2.2.2.2.1.isNone))))
      encIn encS :=
    (ComputableInPolyTime.ite hcond2 hbr2 hbr3).of_enc_eq fun _ => by
      simp only [decide_eq_true_eq]
  unfold hsStep
  exact (ComputableInPolyTime.ite hcond1 hbr1 hinner).of_enc_eq fun _ => by
    simp only [decide_eq_true_eq, encS]

end Papers.arxiv_2308_00501
