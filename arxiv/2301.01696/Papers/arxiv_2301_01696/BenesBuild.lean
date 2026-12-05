module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.BenesPeel
public import Papers.arxiv_2301_01696.SplitCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Beneš Routing Plan Construction for 3-SAT

Given a fixed pattern graph `Q` equipped with a `BenesRouter Q d` (`N = 2 ^ d` input/output ports)
and a 3-CNF formula `φ`, this module constructs a compact `RoutingPlan` (`buildPlan Q d R φ`) in
polynomial time (for fixed `Q, d`) with:
- `rounds ≤ 12 * φ.length / 2 ^ d + 3`,
- `Satisfiable (2 ^ rounds) ↔ φ ∈ ThreeSAT`.
-/

public section

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

namespace Papers.arxiv_2301_01696

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### 1. Constructing the `RoutingPlan` from `φ : CNF ℕ` -/

/-- Number of routing rounds `D = 3 * ⌈max(3 * |φ|, |splitCNF φ|) / 2^d⌉` for `φ`. -/
def numRounds (d : ℕ) (φ : CNF ℕ) : ℕ :=
  let N := 2 ^ d
  let ψ := splitCNF φ
  let M := max (3 * φ.length) ψ.length
  3 * ((M + N - 1) / N)

theorem numRounds_le (d : ℕ) (φ : CNF ℕ) :
    numRounds d φ ≤ 12 * φ.length / 2 ^ d + 3 := by
  unfold numRounds
  have hlen := splitCNF_length_le φ
  have hN : 0 < 2 ^ d := Nat.two_pow_pos d
  have hM : max (3 * φ.length) (splitCNF φ).length ≤ 4 * φ.length := max_le (by omega) hlen
  have hdiv1 : (max (3 * φ.length) (splitCNF φ).length + 2 ^ d - 1) / 2 ^ d ≤
      (4 * φ.length + 2 ^ d - 1) / 2 ^ d :=
    Nat.div_le_div_right (by omega)
  have hdiv2 : (4 * φ.length + 2 ^ d - 1) / 2 ^ d ≤ 4 * φ.length / 2 ^ d + 1 := by
    have h1 : 4 * φ.length + 2 ^ d - 1 ≤ 4 * φ.length + 2 ^ d := by omega
    calc (4 * φ.length + 2 ^ d - 1) / 2 ^ d
        ≤ (4 * φ.length + 2 ^ d) / 2 ^ d := Nat.div_le_div_right h1
      _ = 4 * φ.length / 2 ^ d + 1 := Nat.add_div_right _ hN
  have hmul : 3 * (4 * φ.length / 2 ^ d) ≤ 12 * φ.length / 2 ^ d := by
    have h := Nat.mul_div_le (4 * φ.length) (2 ^ d)
    have h2 : 3 * (4 * φ.length / 2 ^ d) * 2 ^ d ≤ 12 * φ.length := by nlinarith
    exact (Nat.le_div_iff_mul_le hN).mpr h2
  dsimp only
  omega

/-- All literal occurrences `(u, ci, pol)` in `splitCNF φ`, with `u` normalized via
`idxOf` into `[0, 3 * φ.length)` so `u` is directly unary-computable. -/
def realOccs (φ : CNF ℕ) : List ((ℕ × ℕ) × Bool) :=
  let ψ := splitCNF φ
  let varDom := (List.range (3 * φ.length)).map id
  (List.range ψ.length).flatMap fun ci =>
    (ψ.getD ci []).map fun lit => ((varDom.idxOf lit.1, ci), lit.2)

private theorem varDom_idxOf_eq {B u : ℕ} (hu : u < B) :
    ((List.range B).map id).idxOf u = u := by
  have hnod : ((List.range B).map id).Nodup := by simpa using List.nodup_range
  have hlt : u < ((List.range B).map id).length := by simp [hu]
  have hget : ((List.range B).map id)[u]'hlt = u := by simp
  conv_lhs => rw [← hget]
  exact List.Nodup.idxOf_getElem hnod u hlt

theorem mem_realOccs_iff (φ : CNF ℕ) (u ci : ℕ) (pol : Bool) :
    ((u, ci), pol) ∈ realOccs φ ↔
      ci < (splitCNF φ).length ∧ (u, pol) ∈ (splitCNF φ).getD ci [] := by
  unfold realOccs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨ci', hci', ⟨u', p'⟩, hmem, ⟨hu, rfl⟩, rfl⟩
    have hu' : u' < 3 * φ.length :=
      splitCNF_var_lt φ _ (by rw [getD_eq_getElem _ _ hci']; exact List.getElem_mem hci') _ hmem
    rw [varDom_idxOf_eq hu'] at hu
    subst hu
    exact ⟨hci', hmem⟩
  · rintro ⟨hci, hmem⟩
    have hu : u < 3 * φ.length :=
      splitCNF_var_lt φ _ (by rw [getD_eq_getElem _ _ hci]; exact List.getElem_mem hci) _ hmem
    exact ⟨ci, hci, (u, pol), hmem, ⟨varDom_idxOf_eq hu, rfl⟩, rfl⟩

/-- Flattened `2^d × 2^d` real occurrence multiplicity matrix for `φ`. -/
def realMult (d : ℕ) (φ : CNF ℕ) : List ℕ :=
  let N := 2 ^ d
  let occs := realOccs φ
  (List.range (N * N)).map fun k =>
    (occs.filter fun o => o.1.1 % N == k / N && o.1.2 % N == k % N).length

private theorem count_mod_le {M N a : ℕ} (hN : 0 < N) :
    ((List.range M).filter fun x => x % N == a).length ≤ (M + N - 1) / N := by
  have hsub : ((List.range M).filter fun x => x % N == a).length ≤
      ((List.range ((M + N - 1) / N)).map fun q => q * N + a).length := by
    have hnod : ((List.range M).filter fun x => x % N == a).Nodup :=
      List.nodup_range.filter _
    have hsub_list : ∀ x ∈ (List.range M).filter (fun x => x % N == a),
        x ∈ (List.range ((M + N - 1) / N)).map (fun q => q * N + a) := by
      intro x hx
      simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hx
      refine List.mem_map.mpr ⟨x / N, List.mem_range.mpr ?_, by
        have := Nat.div_add_mod x N; rw [hx.2] at this; linarith⟩
      by_contra hge
      push Not at hge
      have h1 : (M + N - 1) / N * N ≤ x / N * N := Nat.mul_le_mul_right N hge
      have h2 : M ≤ (M + N - 1) / N * N := by
        have hdm := Nat.div_add_mod (M + N - 1) N
        have hlt := Nat.mod_lt (M + N - 1) hN
        rw [Nat.mul_comm] at hdm
        omega
      have h3 : x / N * N ≤ x := by rw [Nat.mul_comm]; exact Nat.mul_div_le x N
      omega
    have hcard := Finset.card_le_card (fun x hx =>
      List.mem_toFinset.mpr (hsub_list x (List.mem_toFinset.mp hx)))
    rw [List.toFinset_card_of_nodup hnod] at hcard
    exact hcard.trans (List.toFinset_card_le _)
  simpa using hsub

private theorem realMult_rowSum_le (d : ℕ) (φ : CNF ℕ) {a : ℕ} (ha : a < 2 ^ d) :
    matRowSum (2 ^ d) (realMult d φ) a ≤ numRounds d φ := by
  set N := 2 ^ d
  have hN : 0 < N := Nat.two_pow_pos d
  have hrow_eq : matRowSum N (realMult d φ) a =
      ((realOccs φ).filter fun o => o.1.1 % N == a).length := by
    simp only [matRowSum_def]; unfold realMult
    have hpart : ∀ (l : List ((ℕ × ℕ) × Bool)),
        ((List.range N).map fun b =>
          (l.filter fun o => o.1.1 % N == a && o.1.2 % N == b).length).sum =
        (l.filter fun o => o.1.1 % N == a).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hxa : (x.1.1 % N == a) = true
        · simp only [hxa, Bool.true_and, ↓reduceIte, List.length_cons]
          rw [← ih]
          have hxb : x.1.2 % N < N := Nat.mod_lt _ hN
          rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
          have h1 : ∑ b : Fin N,
              ((if (x.1.2 % N == b.1) = true then
                  x :: xs.filter fun o => o.1.1 % N == a && o.1.2 % N == b.1
                else xs.filter fun o => o.1.1 % N == a && o.1.2 % N == b.1).length) =
              ∑ b : Fin N,
                ((xs.filter fun o => o.1.1 % N == a && o.1.2 % N == b.1).length +
                  if x.1.2 % N = b.1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp_all
          rw [h1, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single ⟨x.1.2 % N, hxb⟩]
          · simp
          · intro b _ hb
            have hne : x.1.2 % N ≠ b.1 := fun h => hb (Fin.ext h.symm)
            simp only [hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hxf : (x.1.1 % N == a) = false := Bool.eq_false_iff.mpr hxa
          simp [hxf, ih]
    rw [← hpart (realOccs φ)]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    have hb' := List.mem_range.mp hb
    have hlt : a * N + b < N * N := by nlinarith
    rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hlt)]
    simp only [List.getElem_map, List.getElem_range]
    have hdiv : (a * N + b) / N = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hb', Nat.add_zero]
    have hmod : (a * N + b) % N = b := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb']
    rw [hdiv, hmod]
  rw [hrow_eq]
  have hsum_u : ((realOccs φ).filter fun o => o.1.1 % N == a).length =
      (((List.range (3 * φ.length)).filter fun u => u % N == a).map fun u =>
        ((realOccs φ).filter fun o => o.1.1 == u).length).sum := by
    have hall_lt : ∀ o ∈ realOccs φ, o.1.1 < 3 * φ.length := fun o ho => by
      obtain ⟨hci, hmem⟩ := (mem_realOccs_iff φ o.1.1 o.1.2 o.2).mp ho
      exact splitCNF_var_lt φ _ (by rw [getD_eq_getElem _ _ hci]; exact List.getElem_mem hci) _ hmem
    have hgen : ∀ (l : List ((ℕ × ℕ) × Bool)), (∀ o ∈ l, o.1.1 < 3 * φ.length) →
        (l.filter fun o => o.1.1 % N == a).length =
        (((List.range (3 * φ.length)).filter fun u => u % N == a).map fun u =>
          (l.filter fun o => o.1.1 == u).length).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hxlt := hl x List.mem_cons_self
        have ih' := ih fun o ho => hl o (List.mem_cons_of_mem _ ho)
        simp only [List.filter_cons]
        by_cases hxa : (x.1.1 % N == a) = true
        · simp only [hxa, ↓reduceIte, List.length_cons, ih']
          have hmem_x : x.1.1 ∈ (List.range (3 * φ.length)).filter fun u => u % N == a :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hxlt, hxa⟩
          have hnod : ((List.range (3 * φ.length)).filter fun u => u % N == a).Nodup :=
            List.nodup_range.filter _
          clear ih ih' hl
          generalize ((List.range (3 * φ.length)).filter fun u => u % N == a) = L at hmem_x hnod ⊢
          induction L with
          | nil => exact absurd hmem_x List.not_mem_nil
          | cons u us ih_u =>
            rw [List.nodup_cons] at hnod
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem_x with rfl | hmem_tail
            · have hnot : ∀ v ∈ us, (x.1.1 == v) = false := fun v hv =>
                beq_false_of_ne fun h => hnod.1 (h ▸ hv)
              have htail : (us.map fun v =>
                  (if (x.1.1 == v) = true then x :: xs.filter (fun o => o.1.1 == v)
                   else xs.filter (fun o => o.1.1 == v)).length) =
                  us.map fun v => (xs.filter (fun o => o.1.1 == v)).length :=
                List.map_congr_left fun v hv => by simp [hnot v hv]
              rw [htail]; simp; omega
            · have hne : (x.1.1 == u) = false :=
                beq_false_of_ne fun h => hnod.1 (h ▸ hmem_tail)
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              rw [Nat.add_assoc, ih_u hmem_tail hnod.2]
        · have hxf : (x.1.1 % N == a) = false := Bool.eq_false_iff.mpr hxa
          simp only [hxf, Bool.false_eq_true, ↓reduceIte]
          rw [ih']
          congr 1
          refine List.map_congr_left fun u hu => ?_
          have hu_mod := (List.mem_filter.mp hu).2
          have hne : (x.1.1 == u) = false := beq_false_of_ne fun h => by
            subst h; exact hxa hu_mod
          simp [hne]
    exact hgen (realOccs φ) hall_lt
  rw [hsum_u]
  have hle3 : ∀ u ∈ (List.range (3 * φ.length)).filter (fun u => u % N == a),
      ((realOccs φ).filter fun o => o.1.1 == u).length ≤ 3 := fun u _ => by
    have hocc := splitCNF_occ_le_three φ u
    rw [List.length_flatMap] at hocc
    have heq : ((realOccs φ).filter fun o => o.1.1 == u).length =
        ((splitCNF φ).map fun c => (c.filter fun l => l.1 == u).length).sum := by
      unfold realOccs
      rw [List.filter_flatMap, List.length_flatMap]
      have hlen_r : (List.range (splitCNF φ).length).map (fun ci =>
          ((((splitCNF φ).getD ci []).map fun lit =>
            ((((List.range (3 * φ.length)).map id).idxOf lit.1, ci), lit.2)).filter
              fun o => o.1.1 == u).length) =
          (List.range (splitCNF φ).length).map (fun ci =>
            (((splitCNF φ).getD ci []).filter fun l => l.1 == u).length) := by
        refine List.map_congr_left fun ci hci => ?_
        have hci' := List.mem_range.mp hci
        rw [List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun lit hlit => ?_
        have hlt := splitCNF_var_lt φ _
          (by rw [getD_eq_getElem _ _ hci']; exact List.getElem_mem hci') _ hlit
        have hidx : (List.range (3 * φ.length)).idxOf lit.1 = lit.1 := by
          simpa using varDom_idxOf_eq hlt
        simp [hidx]
      rw [hlen_r]
      congr 1
      refine List.ext_getElem (by simp) fun ci hci₁ hci₂ => ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_eq_getElem _ _ (by simpa using hci₁)]
    omega
  have hsum_le : (((List.range (3 * φ.length)).filter fun u => u % N == a).map fun u =>
      ((realOccs φ).filter fun o => o.1.1 == u).length).sum ≤
      3 * ((List.range (3 * φ.length)).filter fun u => u % N == a).length := by
    have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ x ∈ l, f x ≤ 3) →
        (l.map f).sum ≤ 3 * l.length := by
      intro l f hf
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hf x List.mem_cons_self
        have := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
        omega
    exact hgen _ _ hle3
  have hcnt := count_mod_le (M := 3 * φ.length) (N := N) (a := a) hN
  have hdiv : (3 * φ.length + N - 1) / N ≤
      (max (3 * φ.length) (splitCNF φ).length + N - 1) / N :=
    Nat.div_le_div_right (by omega)
  unfold numRounds
  dsimp only [N] at hdiv hcnt hsum_le ⊢
  omega

private theorem realMult_colSum_le (d : ℕ) (φ : CNF ℕ) {b : ℕ} (hb : b < 2 ^ d) :
    matColSum (2 ^ d) (realMult d φ) b ≤ numRounds d φ := by
  set N := 2 ^ d
  have hN : 0 < N := Nat.two_pow_pos d
  have hcol_eq : matColSum N (realMult d φ) b =
      ((realOccs φ).filter fun o => o.1.2 % N == b).length := by
    simp only [matColSum_def]; unfold realMult
    have hpart : ∀ (l : List ((ℕ × ℕ) × Bool)),
        ((List.range N).map fun a =>
          (l.filter fun o => o.1.1 % N == a && o.1.2 % N == b).length).sum =
        (l.filter fun o => o.1.2 % N == b).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hxb : (x.1.2 % N == b) = true
        · simp only [hxb, Bool.and_true, ↓reduceIte, List.length_cons]
          rw [← ih]
          have hxa : x.1.1 % N < N := Nat.mod_lt _ hN
          rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
          have h1 : ∑ a : Fin N,
              ((if (x.1.1 % N == a.1) = true then
                  x :: xs.filter fun o => o.1.1 % N == a.1 && o.1.2 % N == b
                else xs.filter fun o => o.1.1 % N == a.1 && o.1.2 % N == b).length) =
              ∑ a : Fin N,
                ((xs.filter fun o => o.1.1 % N == a.1 && o.1.2 % N == b).length +
                  if x.1.1 % N = a.1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> simp_all
          rw [h1, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single ⟨x.1.1 % N, hxa⟩]
          · simp
          · intro a _ ha
            have hne : x.1.1 % N ≠ a.1 := fun h => ha (Fin.ext h.symm)
            simp only [hne, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hxf : (x.1.2 % N == b) = false := Bool.eq_false_iff.mpr hxb
          simp [hxf, ih]
    rw [← hpart (realOccs φ)]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    have ha' := List.mem_range.mp ha
    have hlt : a * N + b < N * N := by nlinarith
    rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hlt)]
    simp only [List.getElem_map, List.getElem_range]
    have hdiv : (a * N + b) / N = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : (a * N + b) % N = b := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [hdiv, hmod]
  rw [hcol_eq]
  have hsum_ci : ((realOccs φ).filter fun o => o.1.2 % N == b).length =
      (((List.range (splitCNF φ).length).filter fun ci => ci % N == b).map fun ci =>
        ((splitCNF φ).getD ci []).length).sum := by
    unfold realOccs
    rw [List.filter_flatMap, List.length_flatMap]
    have h1 : ∀ (l : List ℕ),
        (l.map fun ci =>
          ((((splitCNF φ).getD ci []).map fun lit =>
            ((((List.range (3 * φ.length)).map id).idxOf lit.1, ci), lit.2)).filter
              fun o => o.1.2 % N == b).length).sum =
        ((l.filter fun ci => ci % N == b).map fun ci =>
          ((splitCNF φ).getD ci []).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons ci cis ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have hhead : ((((splitCNF φ).getD ci []).map fun lit =>
            ((((List.range (3 * φ.length)).map id).idxOf lit.1, ci), lit.2)).filter
              fun o => o.1.2 % N == b).length =
            if (ci % N == b) = true then ((splitCNF φ).getD ci []).length else 0 := by
          rw [List.filter_map, List.length_map]
          have hcomp : ((fun o : (ℕ × ℕ) × Bool => o.1.2 % N == b) ∘
              fun lit : ℕ × Bool =>
                ((((List.range (3 * φ.length)).map id).idxOf lit.1, ci), lit.2)) =
              fun _ => (ci % N == b) := rfl
          rw [hcomp]; by_cases hcb : (ci % N == b) = true <;> simp [hcb]
        rw [hhead]
        by_cases hcb : (ci % N == b) = true
        · simp only [hcb, ↓reduceIte, List.map_cons, List.sum_cons]; omega
        · have hcf : (ci % N == b) = false := Bool.eq_false_iff.mpr hcb
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
    exact h1 _
  rw [hsum_ci]
  have hsum_le : (((List.range (splitCNF φ).length).filter fun ci => ci % N == b).map fun ci =>
      ((splitCNF φ).getD ci []).length).sum ≤
      3 * ((List.range (splitCNF φ).length).filter fun ci => ci % N == b).length := by
    have hle3 : ∀ ci ∈ (List.range (splitCNF φ).length).filter (fun ci => ci % N == b),
        ((splitCNF φ).getD ci []).length ≤ 3 := fun ci hci => by
      have hlt := List.mem_range.mp (List.mem_filter.mp hci).1
      rw [getD_eq_getElem _ _ hlt]
      exact splitCNF_width_le φ _ (List.getElem_mem hlt)
    have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ x ∈ l, f x ≤ 3) →
        (l.map f).sum ≤ 3 * l.length := by
      intro l f hf
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hf x List.mem_cons_self
        have := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
        omega
    exact hgen _ _ hle3
  have hcnt := count_mod_le (M := (splitCNF φ).length) (N := N) (a := b) hN
  have hdiv : ((splitCNF φ).length + N - 1) / N ≤
      (max (3 * φ.length) (splitCNF φ).length + N - 1) / N :=
    Nat.div_le_div_right (by omega)
  unfold numRounds
  dsimp only [N] at hdiv hcnt hsum_le ⊢
  omega

/-- Assign each real literal occurrence `(u, ci, pol)` at index `pos` in `realOccs φ` to its
dedicated routing round `t < D` from `peeled`. -/
def assignRounds (d : ℕ) (D : ℕ) (peeled : List (List ℕ × List Bool))
    (occs : List ((ℕ × ℕ) × Bool)) : List (((ℕ × ℕ) × Bool) × ℕ) :=
  let N := 2 ^ d
  (List.range occs.length).map fun pos =>
    let o := occs.getD pos ((0, 0), false)
    let a := o.1.1 % N
    let b := o.1.2 % N
    let rank := ((List.range pos).filter fun j =>
      let o' := occs.getD j ((0, 0), false)
      o'.1.1 % N == a && o'.1.2 % N == b).length
    let matchingRounds := (List.range D).filter fun t =>
      (peeled.getD t ([], [])).1.getD a N == b
    (o, matchingRounds.getD rank 0)

/-- Finite lookup: if `v = R.inPort a` for some `a < 2^d`, return `some a.1`, else `none`. -/
def inPortIdx {Q : Graph} {d : ℕ} (R : BenesRouter Q d) (v : ℕ) : Option ℕ :=
  ((List.range (2 ^ d)).filter fun a =>
    if h : a < 2 ^ d then R.inPort ⟨a, h⟩ == v else false).head?

/-- Finite lookup: if `v = R.outPort b` for some `b < 2^d`, return `some b.1`, else `none`. -/
def outPortIdx {Q : Graph} {d : ℕ} (R : BenesRouter Q d) (v : ℕ) : Option ℕ :=
  ((List.range (2 ^ d)).filter fun b =>
    if h : b < 2 ^ d then R.outPort ⟨b, h⟩ == v else false).head?

/-- Build the compact `RoutingPlan` for `φ : CNF ℕ` over `(Q, d, R)`. -/
noncomputable def buildPlan (Q : Graph) (d : ℕ) (R : BenesRouter Q d) (φ : CNF ℕ) :
    RoutingPlan :=
  let N := 2 ^ d
  let ψ := splitCNF φ
  let D := numRounds d φ
  let occs := realOccs φ
  let padded := padMatrix N D (realMult d φ)
  let peeled := peelMatchings Q d R D padded
  let assigned := assignRounds d D peeled occs
  let qvs := Q.distinctVertices
  let eqC := (List.range qvs.length).map fun qi =>
    match inPortIdx R (qvs.getD qi 0) with
    | none => []
    | some a =>
      let mine := assigned.filter fun e => e.1.1.1 % N == a
      mine.flatMap fun e₁ =>
        (mine.filter fun e₂ => e₂.1.1.1 == e₁.1.1.1).map fun e₂ => (e₁.2, e₂.2)
  let clC := (List.range qvs.length).map fun qi =>
    match outPortIdx R (qvs.getD qi 0) with
    | none => []
    | some b =>
      ((List.range ψ.length).filter fun ci => ci % N == b).map fun ci =>
        (assigned.filter fun e => e.1.1.2 == ci).map fun e => (e.2, e.1.2)
  let edR := (List.range Q.edgeList.length).map fun ei =>
    (List.range D).filter fun t => (peeled.getD t ([], [])).2.getD ei false
  { pattern := Q
    rounds := D
    eqConstraints := eqC
    clauseConstraints := clC
    edgeRounds := edR }

theorem buildPlan_pattern (Q : Graph) (d : ℕ) (R : BenesRouter Q d) (φ : CNF ℕ) :
    (buildPlan Q d R φ).pattern = Q := by
  unfold buildPlan; rfl

theorem buildPlan_rounds_le (Q : Graph) (d : ℕ) (R : BenesRouter Q d) (φ : CNF ℕ) :
    (buildPlan Q d R φ).rounds ≤ 12 * φ.length / 2 ^ d + 3 :=
  numRounds_le d φ

/-! ### 2. Correctness: `(buildPlan Q d R φ).Satisfiable (2 ^ D) ↔ φ ∈ ThreeSAT` -/

private theorem inPortIdx_eq_some_iff {Q : Graph} {d : ℕ} (R : BenesRouter Q d) (v a : ℕ) :
    inPortIdx R v = some a ↔ ∃ ha : a < 2 ^ d, R.inPort ⟨a, ha⟩ = v := by
  unfold inPortIdx
  constructor
  · intro h
    have hmem := List.mem_of_head? h
    simp only [List.mem_filter, List.mem_range] at hmem
    refine ⟨hmem.1, ?_⟩
    simpa [hmem.1] using hmem.2
  · rintro ⟨ha, rfl⟩
    have hfilt : ((List.range (2 ^ d)).filter fun x =>
        if hx : x < 2 ^ d then R.inPort ⟨x, hx⟩ == R.inPort ⟨a, ha⟩ else false) = [a] := by
      have hnod : ((List.range (2 ^ d)).filter fun x =>
          if hx : x < 2 ^ d then R.inPort ⟨x, hx⟩ == R.inPort ⟨a, ha⟩ else false).Nodup :=
        List.nodup_range.filter _
      have hmem : ∀ x, x ∈ ((List.range (2 ^ d)).filter fun x =>
          if hx : x < 2 ^ d then R.inPort ⟨x, hx⟩ == R.inPort ⟨a, ha⟩ else false) ↔ x = a := by
        intro x
        simp only [List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hx, hEq⟩
          simp only [hx, ↓reduceDIte, beq_iff_eq] at hEq
          exact congrArg Fin.val (R.inPort_inj hEq)
        · rintro rfl; simp [ha]
      cases hL : ((List.range (2 ^ d)).filter fun x =>
          if hx : x < 2 ^ d then R.inPort ⟨x, hx⟩ == R.inPort ⟨a, ha⟩ else false) with
      | nil => exact absurd ((hmem a).mpr rfl) (by rw [hL]; simp)
      | cons y ys =>
        have hy : y = a := (hmem y).mp (by rw [hL]; exact List.mem_cons_self)
        subst hy
        cases ys with
        | nil => rfl
        | cons z zs =>
          have hz : z = y := (hmem z).mp (by rw [hL]; simp)
          rw [hL, List.nodup_cons] at hnod
          exact absurd (hz ▸ List.mem_cons_self) hnod.1
    rw [hfilt]; rfl

private theorem outPortIdx_eq_some_iff {Q : Graph} {d : ℕ} (R : BenesRouter Q d) (v b : ℕ) :
    outPortIdx R v = some b ↔ ∃ hb : b < 2 ^ d, R.outPort ⟨b, hb⟩ = v := by
  unfold outPortIdx
  constructor
  · intro h
    have hmem := List.mem_of_head? h
    simp only [List.mem_filter, List.mem_range] at hmem
    refine ⟨hmem.1, ?_⟩
    simpa [hmem.1] using hmem.2
  · rintro ⟨hb, rfl⟩
    have hfilt : ((List.range (2 ^ d)).filter fun x =>
        if hx : x < 2 ^ d then R.outPort ⟨x, hx⟩ == R.outPort ⟨b, hb⟩ else false) = [b] := by
      have hnod : ((List.range (2 ^ d)).filter fun x =>
          if hx : x < 2 ^ d then R.outPort ⟨x, hx⟩ == R.outPort ⟨b, hb⟩ else false).Nodup :=
        List.nodup_range.filter _
      have hmem : ∀ x, x ∈ ((List.range (2 ^ d)).filter fun x =>
          if hx : x < 2 ^ d then R.outPort ⟨x, hx⟩ == R.outPort ⟨b, hb⟩ else false) ↔ x = b := by
        intro x
        simp only [List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hx, hEq⟩
          simp only [hx, ↓reduceDIte, beq_iff_eq] at hEq
          exact congrArg Fin.val (R.outPort_inj hEq)
        · rintro rfl; simp [hb]
      cases hL : ((List.range (2 ^ d)).filter fun x =>
          if hx : x < 2 ^ d then R.outPort ⟨x, hx⟩ == R.outPort ⟨b, hb⟩ else false) with
      | nil => exact absurd ((hmem b).mpr rfl) (by rw [hL]; simp)
      | cons y ys =>
        have hy : y = b := (hmem y).mp (by rw [hL]; exact List.mem_cons_self)
        subst hy
        cases ys with
        | nil => rfl
        | cons z zs =>
          have hz : z = y := (hmem z).mp (by rw [hL]; simp)
          rw [hL, List.nodup_cons] at hnod
          exact absurd (hz ▸ List.mem_cons_self) hnod.1
    rw [hfilt]; rfl

private theorem testBit_along_chain {Q : Graph} {assign : Fin Q.distinctVertices.length → ℕ}
    {t : ℕ} (p : List ℕ) (hp_mem : ∀ v ∈ p, v ∈ Q.vertices)
    (hedge : ∀ i (hi : i + 1 < p.length),
      let u := p[i]
      let v := p[i + 1]
      (assign ⟨Q.distinctVertices.idxOf u,
        List.idxOf_lt_length_of_mem
          (Graph.mem_distinctVertices.mpr (hp_mem u (List.getElem_mem _)))⟩).testBit t =
      (assign ⟨Q.distinctVertices.idxOf v,
        List.idxOf_lt_length_of_mem
          (Graph.mem_distinctVertices.mpr (hp_mem v (List.getElem_mem _)))⟩).testBit t)
    (hne : p ≠ []) :
    (assign ⟨Q.distinctVertices.idxOf (p.head hne),
      List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr
        (hp_mem _ (List.head_mem hne)))⟩).testBit t =
    (assign ⟨Q.distinctVertices.idxOf (p.getLast hne),
      List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr
        (hp_mem _ (List.getLast_mem hne)))⟩).testBit t := by
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hgen : ∀ k (hk : k < p.length),
      (assign ⟨Q.distinctVertices.idxOf (p[0]'hpos),
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr
          (hp_mem _ (List.getElem_mem hpos)))⟩).testBit t =
      (assign ⟨Q.distinctVertices.idxOf (p[k]'hk),
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr
          (hp_mem _ (List.getElem_mem hk)))⟩).testBit t := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (hedge k hk)
  have h0 : p.head hne = p[0]'hpos := List.head_eq_getElem_zero hne
  have hlast : p.getLast hne = p[p.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have h := hgen (p.length - 1) (by omega)
  simp only [h0, hlast]
  exact h

private def natOfBits (D : ℕ) (f : ℕ → Bool) : ℕ :=
  ((List.range D).map fun t => if f t then 2 ^ t else 0).sum

private theorem natOfBits_lt (D : ℕ) (f : ℕ → Bool) : natOfBits D f < 2 ^ D := by
  induction D with
  | zero => simp [natOfBits]
  | succ D ih =>
    unfold natOfBits
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hprev : ((List.range D).map fun t => if f t then 2 ^ t else 0).sum < 2 ^ D := ih
    rw [pow_succ']
    split_ifs <;> omega

private theorem natOfBits_testBit (D : ℕ) (f : ℕ → Bool) {t : ℕ} (ht : t < D) :
    (natOfBits D f).testBit t = f t := by
  induction D generalizing t with
  | zero => omega
  | succ D ih =>
    unfold natOfBits
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    set lo := natOfBits D f
    have hlo : lo < 2 ^ D := natOfBits_lt D f
    by_cases hEq : t = D
    · subst t
      have hdiv_lo : lo / 2 ^ D = 0 := Nat.div_eq_of_lt hlo
      rw [Nat.testBit_eq_decide_div_mod_eq]
      split_ifs with hf
      · change decide ((lo + 2 ^ D) / 2 ^ D % 2 = 1) = f D
        rw [Nat.add_div_right _ (Nat.two_pow_pos D), hdiv_lo]
        simpa using hf.symm
      · change decide ((lo + 0) / 2 ^ D % 2 = 1) = f D
        rw [Nat.add_zero, hdiv_lo]
        simp [hf]
    · have ht' : t < D := by omega
      have ih' := ih ht'
      split_ifs with hf
      · have hdiv_pow : (lo + 2 ^ D) / 2 ^ t = lo / 2 ^ t + 2 ^ (D - t) := by
          have hpow : 2 ^ D = 2 ^ (D - t) * 2 ^ t := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]
        have heven : 2 ^ (D - t) % 2 = 0 := by
          have h1 : 1 ≤ D - t := by omega
          have h2 : 2 ^ (D - t) = 2 * 2 ^ (D - t - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel h1]
          omega
        change (lo + 2 ^ D).testBit t = f t
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_pow, Nat.add_mod, heven, Nat.add_zero,
          Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq]
        exact ih'
      · change (lo + 0).testBit t = f t
        rw [Nat.add_zero]
        exact ih'

private theorem range_split_at {n pos : ℕ} (hpos : pos < n) :
    List.range n = List.range pos ++ [pos] ++
      (List.range (n - pos - 1)).map (· + (pos + 1)) := by
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  simp only [List.getElem_range]
  by_cases c1 : j < pos
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_range]
  · by_cases c2 : j = pos
    · subst c2
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_range, List.length_singleton,
        List.getElem_map, List.getElem_range]
      omega

/-- **Exact Satisfiability Equivalence**: `buildPlan Q d R φ` is satisfiable within `2 ^ rounds`
states if and only if `φ ∈ ThreeSAT`. -/
theorem buildPlan_satisfiable_iff (Q : Graph) (d : ℕ) (R : BenesRouter Q d) (φ : CNF ℕ) :
    (buildPlan Q d R φ).Satisfiable (2 ^ (buildPlan Q d R φ).rounds) ↔ φ ∈ ThreeSAT := by
  rw [← splitCNF_mem_threeSAT_iff φ]
  set N := 2 ^ d
  have hN : 0 < N := Nat.two_pow_pos d
  set ψ := splitCNF φ
  set D := numRounds d φ
  set occs := realOccs φ
  set rm := realMult d φ
  set padded := padMatrix N D rm
  set peeled := peelMatchings Q d R D padded
  set assigned := assignRounds d D peeled occs
  set qvs := Q.distinctVertices
  have hrm_row : ∀ a < N, matRowSum N rm a ≤ D := fun a ha => realMult_rowSum_le d φ ha
  have hrm_col : ∀ b < N, matColSum N rm b ≤ D := fun b hb => realMult_colSum_le d φ hb
  obtain ⟨hpad_row, hpad_col⟩ := padMatrix_regular hN rm hrm_row hrm_col
  obtain ⟨hpeel_len, hpeel_perm, hpeel_cnt⟩ := peelFold_spec Q d R D padded hpad_row hpad_col
  let permOf : (t : ℕ) → t < D → Equiv.Perm (Fin N) := fun t ht => (hpeel_perm t ht).choose
  have hpermOf : ∀ t (ht : t < D),
      peeled.getD t ([], []) =
        ((List.range N).map (fun a => if h : a < N then (permOf t ht ⟨a, h⟩).1 else 0),
         (List.range Q.edgeList.length).map (fun ei => edgeOnAnyPath R (permOf t ht) ei)) :=
    fun t ht => (hpeel_perm t ht).choose_spec
  have hrm_count : ∀ a b : ℕ, a < N → b < N →
      rm.getD (a * N + b) 0 =
        ((List.range occs.length).filter fun j =>
          let o' := occs.getD j ((0, 0), false)
          o'.1.1 % N == a && o'.1.2 % N == b).length := fun a b ha hb => by
    have hidx : a * N + b < N * N := by nlinarith
    have hdiv : (a * N + b) / N = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : (a * N + b) % N = b := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    dsimp only [rm, realMult]
    rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hidx)]
    simp only [List.getElem_map, List.getElem_range]
    change (occs.filter fun o =>
      o.1.1 % N == (a * N + b) / N && o.1.2 % N == (a * N + b) % N).length = _
    rw [hdiv, hmod]
    have hlen_map : occs = (List.range occs.length).map fun j => occs.getD j ((0, 0), false) :=
      List.ext_getElem (by simp) fun j hj _ => by
        simp only [List.getElem_map, List.getElem_range]
        exact (getD_eq_getElem _ _ hj).symm
    conv_lhs => rw [hlen_map]
    rw [List.filter_map, List.length_map]; rfl
  have hmRounds_ge_rm : ∀ (a b : ℕ) (ha : a < N) (hb : b < N),
      rm.getD (a * N + b) 0 ≤
        ((List.range D).filter fun t => (peeled.getD t ([], [])).1.getD a N == b).length := by
    intro a b ha hb
    have hcnt : ((List.range D).filter fun t =>
        (peeled.getD t ([], [])).1.getD a N == b).length = padded.getD (a * N + b) 0 :=
      hpeel_cnt ⟨a, ha⟩ ⟨b, hb⟩
    have hge : rm.getD (a * N + b) 0 ≤ padded.getD (a * N + b) 0 :=
      padMatrix_ge hN rm hrm_row hrm_col (by nlinarith : a * N + b < N * N)
    omega
  have hassign_spec : ∀ pos (hpos : pos < occs.length),
      let entry := assigned.getD pos (((0, 0), false), 0)
      entry.1 = occs.getD pos ((0, 0), false) ∧
      entry.2 < D ∧
      (∀ (ht : entry.2 < D),
        (permOf entry.2 ht ⟨entry.1.1.1 % N, Nat.mod_lt _ hN⟩).1 = entry.1.1.2 % N) := by
    intro pos hpos
    dsimp only
    have hget : assigned.getD pos (((0, 0), false), 0) =
        (occs.getD pos ((0, 0), false),
          ((List.range D).filter fun t =>
            (peeled.getD t ([], [])).1.getD ((occs.getD pos ((0, 0), false)).1.1 % N) N ==
              (occs.getD pos ((0, 0), false)).1.2 % N).getD
            (((List.range pos).filter fun j =>
              let o' := occs.getD j ((0, 0), false)
              o'.1.1 % N == (occs.getD pos ((0, 0), false)).1.1 % N &&
              o'.1.2 % N == (occs.getD pos ((0, 0), false)).1.2 % N).length) 0) := by
      unfold assigned assignRounds
      rw [getD_eq_getElem _ _ (by simp [hpos])]
      simp only [List.getElem_map, List.getElem_range]
      rfl
    rw [hget]
    set o := occs.getD pos ((0, 0), false)
    set a := o.1.1 % N
    set b := o.1.2 % N
    have ha : a < N := Nat.mod_lt _ hN
    have hb : b < N := Nat.mod_lt _ hN
    set rank := ((List.range pos).filter fun j =>
      let o' := occs.getD j ((0, 0), false)
      o'.1.1 % N == a && o'.1.2 % N == b).length
    set mRounds := (List.range D).filter fun t =>
      (peeled.getD t ([], [])).1.getD a N == b
    have hrank_lt_rm : rank < rm.getD (a * N + b) 0 := by
      rw [hrm_count a b ha hb, range_split_at hpos, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have hpos_in : ([pos].filter fun j =>
          let o' := occs.getD j ((0, 0), false)
          o'.1.1 % N == a && o'.1.2 % N == b) = [pos] := by
        simp [o, a, b]
      rw [hpos_in, List.length_singleton]; omega
    have hrank_lt : rank < mRounds.length := lt_of_lt_of_le hrank_lt_rm (hmRounds_ge_rm a b ha hb)
    have hmem_t : mRounds.getD rank 0 ∈ mRounds := by
      rw [getD_eq_getElem _ _ hrank_lt]; exact List.getElem_mem hrank_lt
    have hflt := List.mem_filter.mp hmem_t
    have ht_lt : mRounds.getD rank 0 < D := List.mem_range.mp hflt.1
    refine ⟨rfl, ht_lt, fun ht => ?_⟩
    have hbeq := hflt.2
    rw [hpermOf _ ht] at hbeq
    dsimp only at hbeq
    rw [getD_eq_getElem _ _ (by simp [ha])] at hbeq
    simpa [ha] using hbeq
  have hassign_inj_a : ∀ pos₁ pos₂ (h₁ : pos₁ < occs.length) (h₂ : pos₂ < occs.length),
      (assigned.getD pos₁ (((0, 0), false), 0)).1.1.1 % N =
        (assigned.getD pos₂ (((0, 0), false), 0)).1.1.1 % N →
      (assigned.getD pos₁ (((0, 0), false), 0)).2 =
        (assigned.getD pos₂ (((0, 0), false), 0)).2 →
      pos₁ = pos₂ := by
    intro pos₁ pos₂ h₁ h₂ ha_eq ht_eq
    by_contra hne
    wlog hlt : pos₁ < pos₂ generalizing pos₁ pos₂
    · exact this pos₂ pos₁ h₂ h₁ ha_eq.symm ht_eq.symm (Ne.symm hne) (by omega)
    obtain ⟨he₁, ht₁, hp₁⟩ := hassign_spec pos₁ h₁
    obtain ⟨he₂, ht₂, hp₂⟩ := hassign_spec pos₂ h₂
    have hperm_eq_fn : ∀ t₁ t₂ (h1 : t₁ < D) (h2 : t₂ < D), t₁ = t₂ →
        permOf t₁ h1 = permOf t₂ h2 := fun t₁ t₂ h1 h2 h => by subst h; rfl
    have hb_eq : (occs.getD pos₁ ((0, 0), false)).1.2 % N =
        (occs.getD pos₂ ((0, 0), false)).1.2 % N := by
      rw [← he₁, ← he₂, ← hp₁ ht₁, ← hp₂ ht₂]
      congr 1
      rw [hperm_eq_fn _ _ ht₁ ht₂ ht_eq]
      congr 1
      exact Fin.ext ha_eq
    set o₁ := occs.getD pos₁ ((0, 0), false)
    set a := o₁.1.1 % N
    set b := o₁.1.2 % N
    have ha : a < N := Nat.mod_lt _ hN
    have hb : b < N := Nat.mod_lt _ hN
    have ha2 : (occs.getD pos₂ ((0, 0), false)).1.1 % N = a := by rw [← he₂, ← ha_eq, he₁]
    have hb2 : (occs.getD pos₂ ((0, 0), false)).1.2 % N = b := hb_eq.symm
    set mRounds := (List.range D).filter fun t => (peeled.getD t ([], [])).1.getD a N == b
    have hnod : mRounds.Nodup := List.nodup_range.filter _
    set r₁ := ((List.range pos₁).filter fun j =>
      let o' := occs.getD j ((0, 0), false)
      o'.1.1 % N == a && o'.1.2 % N == b).length
    set r₂ := ((List.range pos₂).filter fun j =>
      let o' := occs.getD j ((0, 0), false)
      o'.1.1 % N == a && o'.1.2 % N == b).length
    have hr12 : r₁ < r₂ := by
      dsimp only [r₁, r₂]
      rw [range_split_at hlt, List.filter_append, List.filter_append, List.length_append,
        List.length_append]
      have hpos1 : ([pos₁].filter fun j =>
          let o' := occs.getD j ((0, 0), false)
          o'.1.1 % N == a && o'.1.2 % N == b) = [pos₁] := by
        simp [o₁, a, b]
      rw [hpos1, List.length_singleton]; omega
    have hr2_lt_rm : r₂ < rm.getD (a * N + b) 0 := by
      rw [hrm_count a b ha hb, range_split_at h₂, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have hpos2 : ([pos₂].filter fun j =>
          let o' := occs.getD j ((0, 0), false)
          o'.1.1 % N == a && o'.1.2 % N == b) = [pos₂] := by
        simp only [List.filter_cons, List.filter_nil, ha2, hb2, beq_self_eq_true, Bool.and_self,
          ↓reduceIte]
      rw [hpos2, List.length_singleton]; omega
    have hr2_lt : r₂ < mRounds.length := lt_of_lt_of_le hr2_lt_rm (hmRounds_ge_rm a b ha hb)
    have hr1_lt : r₁ < mRounds.length := lt_trans hr12 hr2_lt
    have ht1_eq : (assigned.getD pos₁ (((0, 0), false), 0)).2 = mRounds[r₁]'hr1_lt := by
      unfold assigned assignRounds
      rw [getD_eq_getElem _ _ (by simp [h₁])]
      simp only [List.getElem_map, List.getElem_range]
      exact getD_eq_getElem mRounds 0 hr1_lt
    have ht2_eq : (assigned.getD pos₂ (((0, 0), false), 0)).2 = mRounds[r₂]'hr2_lt := by
      unfold assigned assignRounds
      rw [getD_eq_getElem _ _ (by simp [h₂])]
      simp only [List.getElem_map, List.getElem_range]
      change ((List.range D).filter fun t =>
        (peeled.getD t ([], [])).1.getD ((occs.getD pos₂ ((0, 0), false)).1.1 % N) N ==
          (occs.getD pos₂ ((0, 0), false)).1.2 % N).getD
        (((List.range pos₂).filter fun j =>
          let o' := occs.getD j ((0, 0), false)
          o'.1.1 % N == (occs.getD pos₂ ((0, 0), false)).1.1 % N &&
          o'.1.2 % N == (occs.getD pos₂ ((0, 0), false)).1.2 % N).length) 0 = mRounds[r₂]'hr2_lt
      simp only [ha2, hb2]
      exact getD_eq_getElem mRounds 0 hr2_lt
    rw [ht1_eq, ht2_eq] at ht_eq
    have := (List.Nodup.getElem_inj_iff hnod).mp ht_eq
    omega
  constructor
  · -- Soundness: `Satisfiable → ψ ∈ ThreeSAT`
    rintro ⟨assign, _, hval, hedge⟩
    refine ⟨splitCNF_width_le φ, ?_⟩
    classical
    let σ : ℕ → Bool := fun u =>
      if h : ∃ pos < occs.length, (assigned.getD pos (((0, 0), false), 0)).1.1.1 = u then
        let pos := h.choose
        let t := (assigned.getD pos (((0, 0), false), 0)).2
        let qi := qvs.idxOf (R.inPort ⟨u % N, Nat.mod_lt _ hN⟩)
        (assign ⟨qi, List.idxOf_lt_length_of_mem
          (Graph.mem_distinctVertices.mpr (R.inPort_mem _))⟩).testBit t
      else false
    refine ⟨σ, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rw [Clause.eval_eq_true_iff]
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
    let b : Fin N := ⟨ci % N, Nat.mod_lt _ hN⟩
    let qj := qvs.idxOf (R.outPort b)
    have hqj : qj < qvs.length :=
      List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (R.outPort_mem b))
    have hval_b := hval ⟨qj, hqj⟩
    simp only [RoutingPlan.stateValid_def] at hval_b
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hval_b
    have hcl_list : (buildPlan Q d R φ).clauseConstraints.getD qj [] =
        ((List.range ψ.length).filter fun ci' => ci' % N == b.1).map fun ci' =>
          (assigned.filter fun e => e.1.1.2 == ci').map fun e => (e.2, e.1.2) := by
      unfold buildPlan
      dsimp only
      rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hqj)]
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_eq_getElem _ _ hqj, List.getElem_idxOf hqj]
      have hout : outPortIdx R (R.outPort b) = some b.1 :=
        (outPortIdx_eq_some_iff R _ _).mpr ⟨b.2, rfl⟩
      rw [hout]
    have hcl_mem : ((assigned.filter fun e => e.1.1.2 == ci).map fun e => (e.2, e.1.2)) ∈
        (buildPlan Q d R φ).clauseConstraints.getD qj [] := by
      rw [hcl_list]
      exact List.mem_map.mpr ⟨ci, List.mem_filter.mpr ⟨List.mem_range.mpr hci, by simp [b]⟩, rfl⟩
    obtain ⟨⟨t, pol⟩, hmem_lit, hbit_out⟩ := hval_b.2 _ hcl_mem
    obtain ⟨e, he_filt, hEq_lit⟩ := List.mem_map.mp hmem_lit
    rcases Prod.mk.inj hEq_lit with ⟨rfl, rfl⟩
    obtain ⟨he_mem, he_ci⟩ := List.mem_filter.mp he_filt
    have he_ci' : e.1.1.2 = ci := by simpa using he_ci
    obtain ⟨pos, hpos, he_get⟩ := List.mem_iff_getElem.mp he_mem
    have hlen_a : assigned.length = occs.length := by simp [assigned, assignRounds]
    have hpos' : pos < occs.length := by omega
    have he_eq : assigned.getD pos (((0, 0), false), 0) = e := by
      rw [getD_eq_getElem _ _ hpos]; exact he_get
    obtain ⟨ho_eq, ht_lt, hperm_eq⟩ := hassign_spec pos hpos'
    rw [he_eq] at ho_eq ht_lt hperm_eq
    set u := e.1.1.1
    set a : Fin N := ⟨u % N, Nat.mod_lt _ hN⟩
    have hlit_in_c : (u, e.1.2) ∈ ψ[ci] := by
      have hmem_o : e.1 ∈ occs := by
        rw [ho_eq, getD_eq_getElem _ _ hpos']; exact List.getElem_mem hpos'
      have := (mem_realOccs_iff φ u e.1.1.2 e.1.2).mp hmem_o
      rw [he_ci', getD_eq_getElem _ _ hci] at this
      exact this.2
    refine ⟨(u, e.1.2), hlit_in_c, ?_⟩
    let π := permOf e.2 ht_lt
    have hπa : π a = b := Fin.ext (by
      have := hperm_eq ht_lt
      simpa [a, b, he_ci'] using this)
    let p := R.routePaths π a
    have hbit_prop :
        (assign ⟨qvs.idxOf (R.inPort a),
          List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (R.inPort_mem a))⟩).testBit
          e.2 = (assign ⟨qj, hqj⟩).testBit e.2 := by
      have hchain := testBit_along_chain (assign := assign) (t := e.2) p
        (R.path_mem π a) (fun i hi => by
          have hadj_raw : Q.toSimpleGraph.Adj (p[i]'(by omega)) (p[i + 1]'hi) :=
            (List.isChain_iff_getElem.mp (R.path_chain π a)) i hi
          have hadj_ind : Q.induced.Adj
              ⟨p[i]'(by omega), R.path_mem π a _ (List.getElem_mem _)⟩
              ⟨p[i + 1]'hi, R.path_mem π a _ (List.getElem_mem _)⟩ :=
            Q.induced_adj.mpr hadj_raw
          let ei := edgeIdxOf Q hadj_ind
          have hspec := edgeIdxOf_spec Q hadj_ind
          have hcomp := hedge ei
          simp only [RoutingPlan.edgeCompat_def] at hcomp
          simp only [List.all_eq_true, beq_iff_eq] at hcomp
          have ht_in : e.2 ∈ (buildPlan Q d R φ).edgeRounds.getD ei.1 [] := by
            unfold buildPlan
            dsimp only
            rw [getD_eq_getElem _ _ (by simp [ei.2])]
            simp only [List.getElem_map, List.getElem_range, List.mem_filter, List.mem_range]
            refine ⟨ht_lt, ?_⟩
            rw [hpermOf e.2 ht_lt]
            dsimp only
            rw [getD_eq_getElem _ _ (by simp [ei.2])]
            simp only [List.getElem_map, List.getElem_range]
            simp only [edgeOnAnyPath_def]
            rw [List.any_eq_true]
            refine ⟨a.1, List.mem_range.mpr a.2, ?_⟩
            have ha_lt : a.1 < 2 ^ d := a.2
            simp only [ha_lt, ↓reduceDIte]
            have hp_eq : R.routePaths (permOf e.2 ht_lt) ⟨a.1, ha_lt⟩ = p := rfl
            rw [hp_eq]
            simp only [edgeOnPath_def]
            rw [List.any_eq_true]
            refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
            rw [getD_eq_getElem _ _ (by omega), getD_eq_getElem _ _ hi]
            rcases hspec with hs | hs <;> rw [hs] <;> simp
          have hbit_eq := hcomp e.2 ht_in
          rcases hspec with hs | hs
          · have hs' : (buildPlan Q d R φ).pattern.edgeList[ei.1]?.getD (0, 0) =
                (p[i]'(by omega), p[i + 1]'hi) := hs
            simpa [hs'] using hbit_eq
          · have hs' : (buildPlan Q d R φ).pattern.edgeList[ei.1]?.getD (0, 0) =
                (p[i + 1]'hi, p[i]'(by omega)) := hs
            simpa [hs'] using hbit_eq.symm)
        (R.path_nonempty π a)
      simp only [p, R.path_head π a, R.path_last π a, hπa] at hchain
      exact hchain
    have hex_u : ∃ pos₀ < occs.length, (assigned.getD pos₀ (((0, 0), false), 0)).1.1.1 = u :=
      ⟨pos, hpos', by rw [he_eq]⟩
    have hσ_eq : σ u = (assign ⟨qvs.idxOf (R.inPort a),
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (R.inPort_mem a))⟩).testBit
        e.2 := by
      dsimp only [σ]
      simp only [hex_u, ↓reduceDIte]
      set pos₀ := hex_u.choose
      have hpos₀ := hex_u.choose_spec.1
      have hu₀ := hex_u.choose_spec.2
      set e₀ := assigned.getD pos₀ (((0, 0), false), 0)
      let qi := qvs.idxOf (R.inPort a)
      have hqi : qi < qvs.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (R.inPort_mem a))
      have hval_a := hval ⟨qi, hqi⟩
      simp only [RoutingPlan.stateValid_def] at hval_a
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hval_a
      have heq_list : (buildPlan Q d R φ).eqConstraints.getD qi [] =
          (assigned.filter fun x => x.1.1.1 % N == a.1).flatMap fun e₁ =>
            ((assigned.filter fun x => x.1.1.1 % N == a.1).filter fun e₂ =>
              e₂.1.1.1 == e₁.1.1.1).map fun e₂ => (e₁.2, e₂.2) := by
        unfold buildPlan
        dsimp only
        rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hqi)]
        simp only [List.getElem_map, List.getElem_range]
        rw [getD_eq_getElem _ _ hqi, List.getElem_idxOf hqi]
        have hin : inPortIdx R (R.inPort a) = some a.1 :=
          (inPortIdx_eq_some_iff R _ _).mpr ⟨a.2, rfl⟩
        rw [hin]
      have he₀_mem : e₀ ∈ assigned := by
        dsimp only [e₀]; rw [getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hpair_mem : (e₀.2, e.2) ∈ (buildPlan Q d R φ).eqConstraints.getD qi [] := by
        rw [heq_list, List.mem_flatMap]
        refine ⟨e₀, List.mem_filter.mpr ⟨he₀_mem, by simp [hu₀, a]⟩, List.mem_map.mpr ?_⟩
        exact ⟨e, List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨he_mem, by simp [a, u]⟩, by simp [hu₀, u]⟩, rfl⟩
      exact hval_a.1 (e₀.2, e.2) hpair_mem
    dsimp only [Literal.eval]
    rw [hσ_eq, hbit_prop, hbit_out]
  · -- Completeness: `ψ ∈ ThreeSAT → Satisfiable`
    rintro ⟨_, σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    classical
    let bitFn (qi t : ℕ) : Bool :=
      if ht : t < D then
        if h : ∃ (a : Fin N), qvs.getD qi 0 ∈ R.routePaths (permOf t ht) a ∧
            ∃ pos < occs.length,
              (assigned.getD pos (((0, 0), false), 0)).1.1.1 % N = a.1 ∧
              (assigned.getD pos (((0, 0), false), 0)).2 = t
        then σ (assigned.getD h.choose_spec.2.choose (((0, 0), false), 0)).1.1.1
        else false
      else false
    have hbitFn_on_path : ∀ qi (hqi : qi < qvs.length) t (ht : t < D) (a : Fin N),
        qvs[qi] ∈ R.routePaths (permOf t ht) a →
        (∀ pos (hpos : pos < occs.length),
          (assigned.getD pos (((0, 0), false), 0)).1.1.1 % N = a.1 →
          (assigned.getD pos (((0, 0), false), 0)).2 = t →
          bitFn qi t = σ (assigned.getD pos (((0, 0), false), 0)).1.1.1) ∧
        (¬(∃ pos < occs.length,
          (assigned.getD pos (((0, 0), false), 0)).1.1.1 % N = a.1 ∧
          (assigned.getD pos (((0, 0), false), 0)).2 = t) →
          bitFn qi t = false) := by
      intro qi hqi t ht a hv
      constructor
      · intro pos hpos ha_eq ht_eq
        have hex : ∃ a' : Fin N, qvs.getD qi 0 ∈ R.routePaths (permOf t ht) a' ∧
            ∃ pos' < occs.length,
              (assigned.getD pos' (((0, 0), false), 0)).1.1.1 % N = a'.1 ∧
              (assigned.getD pos' (((0, 0), false), 0)).2 = t :=
          ⟨a, by rwa [getD_eq_getElem _ _ hqi], pos, hpos, ha_eq, ht_eq⟩
        dsimp only [bitFn]
        simp only [ht, hex, ↓reduceDIte]
        set a' := hex.choose
        have hv' : qvs[qi] ∈ R.routePaths (permOf t ht) a' := by
          have h1 : qvs.getD qi 0 ∈ R.routePaths (permOf t ht) a' := hex.choose_spec.1
          rwa [getD_eq_getElem _ _ hqi] at h1
        have ha_eq' : a' = a := by
          by_contra hne
          exact R.paths_disjoint (permOf t ht) a' a hne _ hv' hv
        set pos' := hex.choose_spec.2.choose
        have hpos' := hex.choose_spec.2.choose_spec.1
        have ha' := hex.choose_spec.2.choose_spec.2.1
        have ht' := hex.choose_spec.2.choose_spec.2.2
        have hp_eq : pos' = pos :=
          hassign_inj_a pos' pos hpos' hpos
            (by rw [ha', ha_eq]; exact congrArg Fin.val ha_eq') (ht'.trans ht_eq.symm)
        rw [hp_eq]
      · intro hno
        have hnot : ¬∃ a' : Fin N, qvs.getD qi 0 ∈ R.routePaths (permOf t ht) a' ∧
            ∃ pos' < occs.length,
              (assigned.getD pos' (((0, 0), false), 0)).1.1.1 % N = a'.1 ∧
              (assigned.getD pos' (((0, 0), false), 0)).2 = t := by
          rintro ⟨a', hv', pos', hpos', ha', ht'⟩
          rw [getD_eq_getElem _ _ hqi] at hv'
          have ha_eq' : a' = a := by
            by_contra hne
            exact R.paths_disjoint (permOf t ht) a' a hne _ hv' hv
          exact hno ⟨pos', hpos', ha_eq' ▸ ha', ht'⟩
        dsimp only [bitFn]
        simp only [ht, hnot, ↓reduceDIte]
    let assign : Fin (buildPlan Q d R φ).pattern.distinctVertices.length → ℕ :=
      fun i => natOfBits D (bitFn i.1)
    refine ⟨assign, fun i => natOfBits_lt D _, ?_, ?_⟩
    · intro i
      have hi_lt : i.1 < qvs.length := by simpa [buildPlan_pattern] using i.2
      simp only [RoutingPlan.stateValid_def]
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      constructor
      · intro p hp
        unfold buildPlan at hp
        dsimp only at hp
        rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi_lt)] at hp
        simp only [List.getElem_map, List.getElem_range] at hp
        cases hin : inPortIdx R (qvs.getD i.1 0) with
        | none => rw [hin] at hp; simp at hp
        | some aVal =>
          rw [hin] at hp
          obtain ⟨ha, hport⟩ := (inPortIdx_eq_some_iff R _ _).mp hin
          rw [getD_eq_getElem _ _ hi_lt] at hport
          rw [List.mem_flatMap] at hp
          rcases hp with ⟨e₁, he₁, hmem₂⟩
          rcases List.mem_map.mp hmem₂ with ⟨e₂, he₂, rfl⟩
          obtain ⟨he₁_mem, he₁_a⟩ := List.mem_filter.mp he₁
          obtain ⟨he₂_f, he₂_u⟩ := List.mem_filter.mp he₂
          obtain ⟨he₂_mem, he₂_a⟩ := List.mem_filter.mp he₂_f
          have hlen_a : assigned.length = occs.length := by simp [assigned, assignRounds]
          obtain ⟨p₁, hp₁, hget₁⟩ := List.mem_iff_getElem.mp he₁_mem
          obtain ⟨p₂, hp₂, hget₂⟩ := List.mem_iff_getElem.mp he₂_mem
          change p₁ < assigned.length at hp₁
          change p₂ < assigned.length at hp₂
          have heq₁ : assigned.getD p₁ (((0, 0), false), 0) = e₁ := by
            rw [getD_eq_getElem _ _ hp₁]; exact hget₁
          have heq₂ : assigned.getD p₂ (((0, 0), false), 0) = e₂ := by
            rw [getD_eq_getElem _ _ hp₂]; exact hget₂
          have ht₁ : e₁.2 < D := by rw [← heq₁]; exact (hassign_spec p₁ (by omega)).2.1
          have ht₂ : e₂.2 < D := by rw [← heq₂]; exact (hassign_spec p₂ (by omega)).2.1
          have hv₁ : qvs[i.1] ∈ R.routePaths (permOf e₁.2 ht₁) ⟨aVal, ha⟩ := by
            rw [← hport, ← R.path_head (permOf e₁.2 ht₁) ⟨aVal, ha⟩]
            exact List.head_mem _
          have hv₂ : qvs[i.1] ∈ R.routePaths (permOf e₂.2 ht₂) ⟨aVal, ha⟩ := by
            rw [← hport, ← R.path_head (permOf e₂.2 ht₂) ⟨aVal, ha⟩]
            exact List.head_mem _
          have hb₁ := (hbitFn_on_path i.1 hi_lt e₁.2 ht₁ ⟨aVal, ha⟩ hv₁).1 p₁ (by omega)
            (by rw [heq₁]; simpa using he₁_a) (by rw [heq₁])
          have hb₂ := (hbitFn_on_path i.1 hi_lt e₂.2 ht₂ ⟨aVal, ha⟩ hv₂).1 p₂ (by omega)
            (by rw [heq₂]; simpa using he₂_a) (by rw [heq₂])
          rw [beq_iff_eq, natOfBits_testBit D _ ht₁, natOfBits_testBit D _ ht₂, hb₁, hb₂,
            heq₁, heq₂]
          have hu_eq : e₂.1.1.1 = e₁.1.1.1 := by simpa using he₂_u
          rw [hu_eq]
      · intro cl hcl
        unfold buildPlan at hcl
        dsimp only at hcl
        rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi_lt)] at hcl
        simp only [List.getElem_map, List.getElem_range] at hcl
        cases hout : outPortIdx R (qvs.getD i.1 0) with
        | none => rw [hout] at hcl; simp at hcl
        | some bVal =>
          rw [hout] at hcl
          obtain ⟨hb, hport⟩ := (outPortIdx_eq_some_iff R _ _).mp hout
          rw [getD_eq_getElem _ _ hi_lt] at hport
          obtain ⟨ci, hci_f, rfl⟩ := List.mem_map.mp hcl
          obtain ⟨hci_r, hci_b⟩ := List.mem_filter.mp hci_f
          have hci : ci < ψ.length := List.mem_range.mp hci_r
          have hci_b' : ci % N = bVal := by simpa using hci_b
          obtain ⟨⟨u, pol⟩, hlit_mem, hlit_sat⟩ :=
            (Clause.eval_eq_true_iff σ ψ[ci]).mp (hσ ψ[ci] (List.getElem_mem hci))
          have hoccs_mem : ((u, ci), pol) ∈ occs :=
            (mem_realOccs_iff φ u ci pol).mpr ⟨hci, by rwa [getD_eq_getElem _ _ hci]⟩
          obtain ⟨pos, hpos, hget_o⟩ := List.mem_iff_getElem.mp hoccs_mem
          have hlen_a : assigned.length = occs.length := by simp [assigned, assignRounds]
          set e := assigned.getD pos (((0, 0), false), 0)
          obtain ⟨he_o, ht_lt, hperm_eq⟩ := hassign_spec pos hpos
          have he_o' : e.1 = ((u, ci), pol) := by
            rw [he_o, getD_eq_getElem _ _ hpos]; exact hget_o
          have he_mem : e ∈ assigned := by
            dsimp only [e]; rw [getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
          rw [List.any_eq_true]
          refine ⟨(e.2, pol), List.mem_map.mpr ⟨e, List.mem_filter.mpr
            ⟨he_mem, by simp [he_o']⟩, by simp [he_o']⟩, ?_⟩
          set a : Fin N := ⟨u % N, Nat.mod_lt _ hN⟩
          have hπa : permOf e.2 ht_lt a = ⟨bVal, hb⟩ := Fin.ext (by
            have hp := hperm_eq ht_lt
            change (permOf e.2 ht_lt ⟨e.1.1.1 % N, _⟩).1 = e.1.1.2 % N at hp
            simp only [he_o'] at hp
            dsimp only [a]
            rw [← hci_b']; exact hp)
          have hv : qvs[i.1] ∈ R.routePaths (permOf e.2 ht_lt) a := by
            rw [← hport, ← hπa, ← R.path_last (permOf e.2 ht_lt) a]
            exact List.getLast_mem _
          have ha_e : (assigned.getD pos (((0, 0), false), 0)).1.1.1 % N = a.1 := by
            change e.1.1.1 % N = a.1; rw [he_o']
          have hbit := (hbitFn_on_path i.1 hi_lt e.2 ht_lt a hv).1 pos hpos ha_e rfl
          rw [beq_iff_eq, natOfBits_testBit D _ ht_lt, hbit]
          change σ e.1.1.1 = pol
          rw [he_o']
          simpa [Literal.eval] using hlit_sat
    · intro ei
      have hei : ei.1 < Q.edgeList.length := by simpa [buildPlan_pattern] using ei.2
      simp only [RoutingPlan.edgeCompat_def]
      rw [List.all_eq_true]
      intro t ht_in
      unfold buildPlan at ht_in
      dsimp only at ht_in
      rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hei)] at ht_in
      simp only [List.getElem_map, List.getElem_range, List.mem_filter, List.mem_range] at ht_in
      obtain ⟨ht_lt, hmask⟩ := ht_in
      rw [hpermOf t ht_lt] at hmask
      dsimp only at hmask
      rw [getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hei)] at hmask
      simp only [List.getElem_map, List.getElem_range] at hmask
      simp only [edgeOnAnyPath_def] at hmask
      rw [List.any_eq_true] at hmask
      rcases hmask with ⟨aVal, ha_r, hpath⟩
      have ha : aVal < 2 ^ d := List.mem_range.mp ha_r
      simp only [ha, ↓reduceDIte] at hpath
      simp only [edgeOnPath_def] at hpath
      rw [List.any_eq_true] at hpath
      rcases hpath with ⟨idx, hidx, hed⟩
      set p := R.routePaths (permOf t ht_lt) ⟨aVal, ha⟩
      set e := Q.edgeList.getD ei.1 (0, 0)
      have hidx_lt : idx < p.length - 1 := List.mem_range.mp hidx
      have hu_mem : p.getD idx 0 ∈ p := by
        rw [getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hv_mem : p.getD (idx + 1) 0 ∈ p := by
        rw [getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have he_mem : e.1 ∈ p ∧ e.2 ∈ p := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hed
        rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hu_mem, h2 ▸ hv_mem⟩
        · exact ⟨h2 ▸ hv_mem, h1 ▸ hu_mem⟩
      have hhe := Q.of_mem_edgeList (Q.getD_edgeList_mem hei)
      have hi1 : qvs.idxOf e.1 < qvs.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hhe.2.2.1)
      have hi2 : qvs.idxOf e.2 < qvs.length :=
        List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr hhe.2.2.2)
      have h1_p : qvs[qvs.idxOf e.1]'hi1 ∈ p := by rw [List.getElem_idxOf hi1]; exact he_mem.1
      have h2_p : qvs[qvs.idxOf e.2]'hi2 ∈ p := by rw [List.getElem_idxOf hi2]; exact he_mem.2
      dsimp only [assign]
      rw [beq_iff_eq, natOfBits_testBit D _ ht_lt, natOfBits_testBit D _ ht_lt]
      change bitFn (qvs.idxOf e.1) t = bitFn (qvs.idxOf e.2) t
      by_cases hex : ∃ pos < occs.length,
          (assigned.getD pos (((0, 0), false), 0)).1.1.1 % N = aVal ∧
          (assigned.getD pos (((0, 0), false), 0)).2 = t
      · obtain ⟨pos, hpos, ha_eq, ht_eq⟩ := hex
        rw [(hbitFn_on_path _ hi1 t ht_lt ⟨aVal, ha⟩ h1_p).1 pos hpos ha_eq ht_eq,
          (hbitFn_on_path _ hi2 t ht_lt ⟨aVal, ha⟩ h2_p).1 pos hpos ha_eq ht_eq]
      · rw [(hbitFn_on_path _ hi1 t ht_lt ⟨aVal, ha⟩ h1_p).2 hex,
          (hbitFn_on_path _ hi2 t ht_lt ⟨aVal, ha⟩ h2_p).2 hex]

/-! ### 3. Polynomial-Time Computability of `buildPlan Q d R` -/

/-- **Polynomial-Time Plan Builder**: for any fixed `(Q, d, R)`, `φ ↦ buildPlan Q d R φ` is
computable in polynomial time (in `|encCNF φ|`). -/
theorem computableInPolyTime_buildPlan (Q : Graph) (d : ℕ) (R : BenesRouter Q d) :
    ComputableInPolyTime (buildPlan Q d R) encCNF encRoutingPlan := by
  set N := 2 ^ d
  have hψ : ComputableInPolyTime splitCNF encCNF encCNF := computableInPolyTime_splitCNF
  have hφlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary := by
    unfold encCNF
    exact ComputableInPolyTime.length (enc := encList (encPair encNat encBool))
  have hψlen : ComputableInPolyTime (fun φ : CNF ℕ => (splitCNF φ).length) encCNF encUnary :=
    hφlen.comp hψ
  have hD : ComputableInPolyTime (numRounds d) encCNF encUnary := by
    unfold numRounds
    have h3φ := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hφlen
    have hM := computableInPolyTime_unaryMax h3φ hψlen
    have hnum := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const N))
      (ComputableInPolyTime.const 1)
    have hdiv := (ComputableInPolyTime.unary_div_const N).comp hnum
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hdiv
  let encOcc := encPair (encPair encUnary encUnary) encBool
  have hoccs : ComputableInPolyTime realOccs encCNF (encList encOcc) := by
    unfold realOccs
    have hψrange := ComputableInPolyTime.range.comp hψlen
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun (φ : CNF ℕ) (ci : ℕ) =>
        ((splitCNF φ).getD ci []).map fun lit =>
          ((((List.range (3 * φ.length)).map id).idxOf lit.1, ci), lit.2)) hψrange ?_
    let encP := encPair encCNF encUnary
    have hφP := ComputableInPolyTime.fst encCNF encUnary
    have hciP := ComputableInPolyTime.snd encCNF encUnary
    have hclP := ComputableInPolyTime.listGetDWithInput (hψ.comp hφP) hciP []
    refine ComputableInPolyTime.mapWithInput
      (f := fun (p : CNF ℕ × ℕ) (lit : ℕ × Bool) =>
        ((((List.range (3 * p.1.length)).map id).idxOf lit.1, p.2), lit.2)) hclP ?_
    let encLit := encPair encNat encBool
    let encQ := encPair encP encLit
    have hpQ := ComputableInPolyTime.fst encP encLit
    have hlitQ := ComputableInPolyTime.snd encP encLit
    have hφQ := hφP.comp hpQ
    have hciQ := hciP.comp hpQ
    have hvarDomQ : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × (ℕ × Bool) => (List.range (3 * q.1.1.length)).map id)
        encQ (encList encNat) :=
      (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) (hφlen.comp hφQ)))
    have huQ : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × (ℕ × Bool) =>
          ((List.range (3 * q.1.1.length)).map id).idxOf q.2.1) encQ encUnary :=
      ComputableInPolyTime.idxOfWithInput hvarDomQ
        ((ComputableInPolyTime.fst encNat encBool).comp hlitQ)
    have hpolQ := (ComputableInPolyTime.snd encNat encBool).comp hlitQ
    exact (huQ.prod hciQ).prod hpolQ
  have hrm : ComputableInPolyTime (realMult d) encCNF (encList encUnary) := by
    unfold realMult
    refine ComputableInPolyTime.mapConst (List.range (N * N)) fun k _ => ?_
    have hfilt : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          (realOccs φ).filter fun o => o.1.1 % N == k / N && o.1.2 % N == k % N)
        encCNF (encList encOcc) := by
      refine ComputableInPolyTime.filterWithInput
        (test := fun (_ : CNF ℕ) (o : (ℕ × ℕ) × Bool) =>
          o.1.1 % N == k / N && o.1.2 % N == k % N) hoccs ?_
      have ho := ComputableInPolyTime.snd encCNF encOcc
      have ho1 := (ComputableInPolyTime.fst (encPair encUnary encUnary) encBool).comp ho
      have hu := (ComputableInPolyTime.fst encUnary encUnary).comp ho1
      have hci := (ComputableInPolyTime.snd encUnary encUnary).comp ho1
      have hc1 := ComputableInPolyTime.unary_beq'
        (ComputableInPolyTime.unary_mod' hu (ComputableInPolyTime.const N))
        (ComputableInPolyTime.const (k / N))
      have hc2 := ComputableInPolyTime.unary_beq'
        (ComputableInPolyTime.unary_mod' hci (ComputableInPolyTime.const N))
        (ComputableInPolyTime.const (k % N))
      exact ComputableInPolyTime.bool_and' hc1 hc2
    exact (ComputableInPolyTime.length (enc := encOcc)).comp hfilt
  have hpadded : ComputableInPolyTime
      (fun φ : CNF ℕ => padMatrix N (numRounds d φ) (realMult d φ))
      encCNF (encList encUnary) :=
    (computableInPolyTime_padMatrixAux N (N * N)).comp (hD.prod hrm)
  let encRes := encPair (encList encUnary) encBits
  let encSt := encPair (encList encUnary) (encList encRes)
  have hpeeled : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        peelMatchings Q d R (numRounds d φ) (padMatrix N (numRounds d φ) (realMult d φ)))
      encCNF (encList encRes) := by
    obtain ⟨growth, hgrowth⟩ := peelStep_enc_growth Q d R
    have hfold : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          (List.range (numRounds d φ)).foldl (peelStep Q d R)
            (padMatrix N (numRounds d φ) (realMult d φ), []))
        encCNF encSt :=
      ComputableInPolyTime.foldl_of_bounded_growth
        (ComputableInPolyTime.range.comp hD)
        (hpadded.prod (ComputableInPolyTime.const []))
        (computableInPolyTime_peelStep Q d R)
        hgrowth
    exact (ComputableInPolyTime.snd (encList encUnary) (encList encRes)).comp hfold
  let encAss := encPair encOcc encUnary
  have hassigned : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        assignRounds d (numRounds d φ)
          (peelMatchings Q d R (numRounds d φ) (padMatrix N (numRounds d φ) (realMult d φ)))
          (realOccs φ))
      encCNF (encList encAss) := by
    unfold assignRounds
    have horange := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length (enc := encOcc)).comp hoccs)
    refine ComputableInPolyTime.mapWithInput
      (f := fun (φ : CNF ℕ) (pos : ℕ) =>
        let occs := realOccs φ
        let D := numRounds d φ
        let peeled := peelMatchings Q d R D (padMatrix N D (realMult d φ))
        let o := occs.getD pos ((0, 0), false)
        let a := o.1.1 % N
        let b := o.1.2 % N
        let rank := ((List.range pos).filter fun j =>
          let o' := occs.getD j ((0, 0), false)
          o'.1.1 % N == a && o'.1.2 % N == b).length
        let matchingRounds := (List.range D).filter fun t =>
          (peeled.getD t ([], [])).1.getD a N == b
        (o, matchingRounds.getD rank 0)) horange ?_
    let encP := encPair encCNF encUnary
    have hφP := ComputableInPolyTime.fst encCNF encUnary
    have hposP := ComputableInPolyTime.snd encCNF encUnary
    have hoccsP := hoccs.comp hφP
    have hDP := hD.comp hφP
    have hpeeledP := hpeeled.comp hφP
    have hoP := ComputableInPolyTime.listGetDWithInput hoccsP hposP ((0, 0), false)
    have ho1P := (ComputableInPolyTime.fst (encPair encUnary encUnary) encBool).comp hoP
    have haP := ComputableInPolyTime.unary_mod'
      ((ComputableInPolyTime.fst encUnary encUnary).comp ho1P) (ComputableInPolyTime.const N)
    have hbP := ComputableInPolyTime.unary_mod'
      ((ComputableInPolyTime.snd encUnary encUnary).comp ho1P) (ComputableInPolyTime.const N)
    have hrankP : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          ((List.range p.2).filter fun j =>
            let o' := (realOccs p.1).getD j ((0, 0), false)
            let o := (realOccs p.1).getD p.2 ((0, 0), false)
            o'.1.1 % N == o.1.1 % N && o'.1.2 % N == o.1.2 % N).length) encP encUnary := by
      have hfilt : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ =>
            (List.range p.2).filter fun j =>
              let o' := (realOccs p.1).getD j ((0, 0), false)
              let o := (realOccs p.1).getD p.2 ((0, 0), false)
              o'.1.1 % N == o.1.1 % N && o'.1.2 % N == o.1.2 % N) encP (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hposP) ?_
        have hpQ := ComputableInPolyTime.fst encP encUnary
        have hjQ := ComputableInPolyTime.snd encP encUnary
        have ho' := ComputableInPolyTime.listGetDWithInput (hoccsP.comp hpQ) hjQ ((0, 0), false)
        have ho1' := (ComputableInPolyTime.fst (encPair encUnary encUnary) encBool).comp ho'
        have ha' := ComputableInPolyTime.unary_mod'
          ((ComputableInPolyTime.fst encUnary encUnary).comp ho1') (ComputableInPolyTime.const N)
        have hb' := ComputableInPolyTime.unary_mod'
          ((ComputableInPolyTime.snd encUnary encUnary).comp ho1') (ComputableInPolyTime.const N)
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_beq' ha' (haP.comp hpQ))
          (ComputableInPolyTime.unary_beq' hb' (hbP.comp hpQ))
      exact (ComputableInPolyTime.length (enc := encUnary)).comp hfilt
    have hmRoundsP : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          let D := numRounds d p.1
          let peeled := peelMatchings Q d R D (padMatrix N D (realMult d p.1))
          let o := (realOccs p.1).getD p.2 ((0, 0), false)
          (List.range D).filter fun t =>
            (peeled.getD t ([], [])).1.getD (o.1.1 % N) N == o.1.2 % N)
        encP (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hDP) ?_
      have hpQ := ComputableInPolyTime.fst encP encUnary
      have htQ := ComputableInPolyTime.snd encP encUnary
      have hresQ := ComputableInPolyTime.listGetDWithInput (hpeeledP.comp hpQ) htQ ([], [])
      have hpermQ := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hresQ
      have hvalQ := ComputableInPolyTime.listGetDWithInput hpermQ (haP.comp hpQ) N
      exact ComputableInPolyTime.unary_beq' hvalQ (hbP.comp hpQ)
    exact hoP.prod (ComputableInPolyTime.listGetDWithInput hmRoundsP hrankP 0)
  have heqC : ComputableInPolyTime (fun φ => (buildPlan Q d R φ).eqConstraints)
      encCNF (encList (encList (encPair encUnary encUnary))) := by
    unfold buildPlan
    refine ComputableInPolyTime.mapConst (List.range Q.distinctVertices.length) fun qi _ => ?_
    cases hport : inPortIdx R (Q.distinctVertices.getD qi 0) with
    | none =>
      exact ComputableInPolyTime.const (encIn := encCNF)
        (encOut := encList (encPair encUnary encUnary)) []
    | some a =>
      have hmine : ComputableInPolyTime
          (fun φ : CNF ℕ =>
            (assignRounds d (numRounds d φ)
              (peelMatchings Q d R (numRounds d φ)
                (padMatrix N (numRounds d φ) (realMult d φ)))
              (realOccs φ)).filter fun e => e.1.1.1 % N == a) encCNF (encList encAss) := by
        refine ComputableInPolyTime.filterWithInput hassigned ?_
        have he := ComputableInPolyTime.snd encCNF encAss
        have hu := (ComputableInPolyTime.fst encUnary encUnary).comp
          ((ComputableInPolyTime.fst (encPair encUnary encUnary) encBool).comp
            ((ComputableInPolyTime.fst encOcc encUnary).comp he))
        exact ComputableInPolyTime.unary_beq'
          (ComputableInPolyTime.unary_mod' hu (ComputableInPolyTime.const N))
          (ComputableInPolyTime.const a)
      refine ComputableInPolyTime.flatMapWithInput hmine ?_
      let encP := encPair encCNF encAss
      have hφP := ComputableInPolyTime.fst encCNF encAss
      have he1P := ComputableInPolyTime.snd encCNF encAss
      have hu1P := (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) encBool).comp
          ((ComputableInPolyTime.fst encOcc encUnary).comp he1P))
      have ht1P := (ComputableInPolyTime.snd encOcc encUnary).comp he1P
      have hfilt2 : ComputableInPolyTime
          (fun p : CNF ℕ × (((ℕ × ℕ) × Bool) × ℕ) =>
            ((assignRounds d (numRounds d p.1)
              (peelMatchings Q d R (numRounds d p.1)
                (padMatrix N (numRounds d p.1) (realMult d p.1)))
              (realOccs p.1)).filter fun e => e.1.1.1 % N == a).filter
              fun e₂ => e₂.1.1.1 == p.2.1.1.1) encP (encList encAss) := by
        refine ComputableInPolyTime.filterWithInput (hmine.comp hφP) ?_
        have hpQ := ComputableInPolyTime.fst encP encAss
        have he2Q := ComputableInPolyTime.snd encP encAss
        have hu2Q := (ComputableInPolyTime.fst encUnary encUnary).comp
          ((ComputableInPolyTime.fst (encPair encUnary encUnary) encBool).comp
            ((ComputableInPolyTime.fst encOcc encUnary).comp he2Q))
        exact ComputableInPolyTime.unary_beq' hu2Q (hu1P.comp hpQ)
      refine ComputableInPolyTime.mapWithInput hfilt2 ?_
      have hpQ := ComputableInPolyTime.fst encP encAss
      have he2Q := ComputableInPolyTime.snd encP encAss
      exact (ht1P.comp hpQ).prod ((ComputableInPolyTime.snd encOcc encUnary).comp he2Q)
  have hclC : ComputableInPolyTime (fun φ => (buildPlan Q d R φ).clauseConstraints)
      encCNF (encList (encList (encList (encPair encUnary encBool)))) := by
    unfold buildPlan
    refine ComputableInPolyTime.mapConst (List.range Q.distinctVertices.length) fun qi _ => ?_
    cases hport : outPortIdx R (Q.distinctVertices.getD qi 0) with
    | none =>
      exact ComputableInPolyTime.const (encIn := encCNF)
        (encOut := encList (encList (encPair encUnary encBool))) []
    | some b =>
      have hcis : ComputableInPolyTime
          (fun φ : CNF ℕ => (List.range (splitCNF φ).length).filter fun ci => ci % N == b)
          encCNF (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hψlen) ?_
        have hci := ComputableInPolyTime.snd encCNF encUnary
        exact ComputableInPolyTime.unary_beq'
          (ComputableInPolyTime.unary_mod' hci (ComputableInPolyTime.const N))
          (ComputableInPolyTime.const b)
      refine ComputableInPolyTime.mapWithInput hcis ?_
      let encP := encPair encCNF encUnary
      have hφP := ComputableInPolyTime.fst encCNF encUnary
      have hciP := ComputableInPolyTime.snd encCNF encUnary
      have hfilt : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ =>
            (assignRounds d (numRounds d p.1)
              (peelMatchings Q d R (numRounds d p.1)
                (padMatrix N (numRounds d p.1) (realMult d p.1)))
              (realOccs p.1)).filter fun e => e.1.1.2 == p.2) encP (encList encAss) := by
        refine ComputableInPolyTime.filterWithInput (hassigned.comp hφP) ?_
        have hpQ := ComputableInPolyTime.fst encP encAss
        have heQ := ComputableInPolyTime.snd encP encAss
        have hciE := (ComputableInPolyTime.snd encUnary encUnary).comp
          ((ComputableInPolyTime.fst (encPair encUnary encUnary) encBool).comp
            ((ComputableInPolyTime.fst encOcc encUnary).comp heQ))
        exact ComputableInPolyTime.unary_beq' hciE (hciP.comp hpQ)
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      have heQ := ComputableInPolyTime.snd encP encAss
      have htQ := (ComputableInPolyTime.snd encOcc encUnary).comp heQ
      have hpolQ := (ComputableInPolyTime.snd (encPair encUnary encUnary) encBool).comp
        ((ComputableInPolyTime.fst encOcc encUnary).comp heQ)
      exact htQ.prod hpolQ
  have hedR : ComputableInPolyTime (fun φ => (buildPlan Q d R φ).edgeRounds)
      encCNF (encList (encList encUnary)) := by
    unfold buildPlan
    refine ComputableInPolyTime.mapConst (List.range Q.edgeList.length) fun ei _ => ?_
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hD) ?_
    have hφP := ComputableInPolyTime.fst encCNF encUnary
    have htP := ComputableInPolyTime.snd encCNF encUnary
    have hresP := ComputableInPolyTime.listGetDWithInput (hpeeled.comp hφP) htP ([], [])
    have hmaskP := (ComputableInPolyTime.snd (encList encUnary) encBits).comp hresP
    exact ComputableInPolyTime.bitsGetDWithInput hmaskP (ComputableInPolyTime.const ei) false
  exact encRoutingPlan_mk_polyTime (ComputableInPolyTime.const Q) hD heqC hclC hedR

end Papers.arxiv_2301_01696
