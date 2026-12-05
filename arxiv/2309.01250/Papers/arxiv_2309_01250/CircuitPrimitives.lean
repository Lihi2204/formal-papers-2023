module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01250.QuantumCircuits
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Layers, Log-Depth Fanout & AND Trees, and the Grover Diffuser

This module builds the polylogarithmic-depth parallel quantum circuit primitives over
`LayeredCircuit` (`Papers.arxiv_2309_01250.QuantumCircuits`):

- `parH`, `parX`: single-layer parallel Hadamard and NOT gates (`depth ≤ 1`) with exact
  computational-basis amplitudes.
- `fanoutTree`: balanced CNOT fanout tree copying one qubit into `k ≥ 1` wires in depth
  `≤ ⌈log₂ k⌉`.
- `andTree`: balanced read-only Toffoli AND-tree computing the conjunction of `k ≥ 1` bits using
  `k - 1` clean ancillas in depth `≤ ⌈log₂ k⌉`.
- `diffuserCircuit`: the `p`-qubit Grover diffuser (`main.tex:448, 543`) achieving exact reflection
  `2 |+^p⟩⟨+^p| - I` on the index register in depth `≤ 2 ⌈log₂ p⌉ + 9 = O(log log n)`.
-/

public section

namespace Papers.arxiv_2309_01250

open Cslib.Quantum Finset

/-! ### Parallel Single-Qubit Layers -/

/-- Parallel `H` layer on an embedding `ws : Fin p ↪ Fin m` (depth `≤ 1`). -/
noncomputable def parH {m p : ℕ} (ws : Fin p ↪ Fin m) : LayeredCircuit m :=
  LayeredCircuit.parList (List.ofFn (fun i : Fin p ↦ hGate (ws i))) (by
    rw [List.pairwise_ofFn]
    intro i j hij
    rw [wireSet_hGate, wireSet_hGate, Finset.disjoint_singleton]
    exact fun h ↦ hij.ne (ws.injective h))

theorem depth_parH_le {m p : ℕ} (ws : Fin p ↪ Fin m) : (parH ws).depth ≤ 1 :=
  LayeredCircuit.depth_parList_le _ _ fun C hC ↦ by
    rcases List.mem_ofFn.mp hC with ⟨i, rfl⟩; simp

theorem wireSet_parH {m p : ℕ} (ws : Fin p ↪ Fin m) :
    (parH ws).wireSet = Finset.univ.image ws := by
  ext j
  simp only [parH, LayeredCircuit.mem_wireSet_parList, List.mem_ofFn, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hj⟩
    rw [wireSet_hGate, Finset.mem_singleton] at hj
    exact ⟨i, hj.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨hGate (ws i), ⟨i, rfl⟩, by simp [wireSet_hGate]⟩

/-- Parallel `X` layer on an embedding `ws : Fin p ↪ Fin m` (depth `≤ 1`). -/
noncomputable def parX {m p : ℕ} (ws : Fin p ↪ Fin m) : LayeredCircuit m :=
  LayeredCircuit.parList (List.ofFn (fun i : Fin p ↦ xGate (ws i))) (by
    rw [List.pairwise_ofFn]
    intro i j hij
    rw [wireSet_xGate, wireSet_xGate, Finset.disjoint_singleton]
    exact fun h ↦ hij.ne (ws.injective h))

theorem depth_parX_le {m p : ℕ} (ws : Fin p ↪ Fin m) : (parX ws).depth ≤ 1 :=
  LayeredCircuit.depth_parList_le _ _ fun C hC ↦ by
    rcases List.mem_ofFn.mp hC with ⟨i, rfl⟩; simp

theorem wireSet_parX {m p : ℕ} (ws : Fin p ↪ Fin m) :
    (parX ws).wireSet = Finset.univ.image ws := by
  ext j
  simp only [parX, LayeredCircuit.mem_wireSet_parList, List.mem_ofFn, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hj⟩
    rw [wireSet_xGate, Finset.mem_singleton] at hj
    exact ⟨i, hj.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨xGate (ws i), ⟨i, rfl⟩, by simp [wireSet_xGate]⟩

/-- Basis action of `parX ws`: flips every bit in the image of `ws`. -/
theorem eval_parX_ket {m p : ℕ} (ws : Fin p ↪ Fin m) (x : Fin m → Bool) :
    (parX ws).eval (ket x) =
      ket (fun j ↦ if ∃ i, ws i = j then !x j else x j) := by
  have hlist : ∀ (l : List (Fin m)), l.Nodup → ∀ y : Fin m → Bool,
      (LayeredCircuit.seqList (l.map xGate)).eval (ket y) =
        ket (fun j ↦ if j ∈ l then !y j else y j) := by
    intro l
    induction l with
    | nil =>
      intro _ y; simp
    | cons a l ih =>
      intro hnd y
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, LayeredCircuit.seqList_cons, LayeredCircuit.eval_seq,
        eval_xGate_ket, ih hnd.2]
      congr 1
      funext j
      by_cases hja : j = a
      · subst hja; simp [hnd.1]
      · simp [hja]
  rw [parX, LayeredCircuit.eval_parList]
  have hmap : List.ofFn (fun i : Fin p ↦ xGate (ws i)) = (List.ofFn ws).map xGate := by
    rw [List.map_ofFn]; rfl
  have hnd : (List.ofFn ws).Nodup := by
    rw [List.nodup_ofFn]; exact ws.injective
  rw [hmap, hlist _ hnd x]
  congr 1
  funext j
  simp [List.mem_ofFn]

/-- Exact computational-basis amplitude of `parH ws` applied to `|x⟩`. -/
theorem eval_parH_ket_apply {m p : ℕ} (ws : Fin p ↪ Fin m) (x z : Fin m → Bool) :
    ((parH ws).eval (ket x)).ofLp z =
      if ∀ j, (¬∃ i, ws i = j) → z j = x j then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p *
          ∏ i : Fin p, (if z (ws i) && x (ws i) then (-1 : ℂ) else 1)
      else 0 := by
  classical
  have hlist : ∀ (l : List (Fin m)), l.Nodup → ∀ y z : Fin m → Bool,
      ((LayeredCircuit.seqList (l.map hGate)).eval (ket y)).ofLp z =
        if ∀ j, j ∉ l → z j = y j then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l.length *
            ∏ j ∈ l.toFinset, (if z j && y j then (-1 : ℂ) else 1)
        else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ y z
      simp only [List.map_nil, LayeredCircuit.seqList_nil, LayeredCircuit.eval_empty, ket_apply,
        List.not_mem_nil, not_false_eq_true, forall_const, List.length_nil, pow_zero,
        List.toFinset_nil, Finset.prod_empty, mul_one]
      have : (z = y) ↔ (∀ j, z j = y j) := funext_iff
      rw [if_congr this rfl rfl]
    | cons a l ih =>
      intro hnd y z
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, LayeredCircuit.seqList_cons, LayeredCircuit.eval_seq,
        eval_hGate_ket, map_smul, map_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        ih hnd.2]
      have ha_not : a ∉ l.toFinset := by simp [hnd.1]
      have hfin : (a :: l).toFinset = insert a l.toFinset := by simp
      rw [hfin, Finset.prod_insert ha_not, List.length_cons, pow_succ']
      by_cases hoff : ∀ j, j ∉ a :: l → z j = y j
      · simp only [eq_true hoff, ↓reduceIte]
        have hcond (b : Bool) : (∀ j, j ∉ l → z j = Function.update y a b j) ↔ z a = b := by
          constructor
          · intro h; simpa using h a hnd.1
          · intro h j hjl
            by_cases hja : j = a
            · subst hja; simpa using h
            · rw [Function.update_of_ne hja]
              exact hoff j (by simp [hja, hjl])
        have hprod (b : Bool) :
            (∏ j ∈ l.toFinset, (if z j && Function.update y a b j then (-1 : ℂ) else 1)) =
              ∏ j ∈ l.toFinset, (if z j && y j then (-1 : ℂ) else 1) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha_not (h ▸ hj)
          rw [Function.update_of_ne hja]
        rw [if_congr (hcond false) rfl rfl, if_congr (hcond true) rfl rfl, hprod false, hprod true]
        cases hza : z a <;> cases hya : y a <;> simp <;> ring
      · simp only [eq_false hoff, ↓reduceIte]
        have hnot (b : Bool) : ¬∀ j, j ∉ l → z j = Function.update y a b j := by
          intro h; apply hoff; intro j hj
          have hja : j ≠ a := fun heq ↦ hj (by simp [heq])
          have hjl : j ∉ l := fun hmem ↦ hj (by simp [hmem])
          simpa [Function.update_of_ne hja] using h j hjl
        simp [hnot false, hnot true]
  rw [parH, LayeredCircuit.eval_parList]
  have hmap : List.ofFn (fun i : Fin p ↦ hGate (ws i)) = (List.ofFn ws).map hGate := by
    rw [List.map_ofFn]; rfl
  have hnd : (List.ofFn ws).Nodup := by
    rw [List.nodup_ofFn]; exact ws.injective
  rw [hmap, hlist _ hnd x z, List.length_ofFn]
  have hmem : ∀ j, j ∉ List.ofFn ws ↔ ¬∃ i, ws i = j := fun j ↦ by simp [List.mem_ofFn]
  have htoFin : (List.ofFn ws).toFinset = Finset.univ.image ws := by
    ext j; simp [List.mem_ofFn]
  rw [htoFin, Finset.prod_image (fun a _ b _ h ↦ ws.injective h)]
  exact if_congr (forall_congr' fun j ↦ imp_congr_left (hmem j)) rfl rfl

/-- `(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p = (((Real.sqrt (2 ^ p))⁻¹ : ℝ) : ℂ)`. -/
theorem inv_sqrt_two_pow (p : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p = (((Real.sqrt ((2 ^ p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hsqrt : (Real.sqrt 2) ^ p = Real.sqrt ((2 ^ p : ℕ) : ℝ) := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ, ih]
      push_cast
      rw [pow_succ, Real.sqrt_mul (by positivity)]
  rw [← Complex.ofReal_pow, inv_pow, hsqrt]

/-! ### Balanced CNOT Fanout Tree -/

/-- Internal helper building the balanced CNOT fanout tree together with its wire-set bound. -/
private noncomputable def fanoutTreeAux {m : ℕ} :
    (k : ℕ) → (ws : Fin k ↪ Fin m) →
    { C : LayeredCircuit m // C.wireSet ⊆ Finset.univ.image ws }
  | k, ws =>
    if hk : k ≤ 1 then
      ⟨LayeredCircuit.empty m, Finset.empty_subset _⟩
    else
      let l := (k + 1) / 2
      let r := k - l
      let wsL : Fin l ↪ Fin m :=
        ⟨fun i ↦ ws ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (ws.injective h))⟩
      let wsR : Fin r ↪ Fin m :=
        ⟨fun i ↦ ws ⟨l + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (ws.injective h); exact Fin.ext (by omega)⟩
      let cL := fanoutTreeAux l wsL
      let cR := fanoutTreeAux r wsR
      have h0l : ws ⟨0, by omega⟩ ≠ ws ⟨l, by omega⟩ := fun h ↦ by
        have := Fin.mk.inj (ws.injective h); omega
      have hdisj : Disjoint cL.1.wireSet cR.1.wireSet := by
        refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
        rcases Finset.mem_image.mp (cL.2 hj1) with ⟨a, _, ha⟩
        rcases Finset.mem_image.mp (cR.2 hj2) with ⟨b, _, hb⟩
        have heq := Fin.mk.inj (ws.injective (ha.trans hb.symm))
        omega
      ⟨LayeredCircuit.seq (cnotGate (ws ⟨0, by omega⟩) (ws ⟨l, by omega⟩) h0l)
        (LayeredCircuit.par cL.1 cR.1 hdisj), by
          intro j hj
          rw [LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_par, wireSet_cnotGate,
            Finset.mem_union, Finset.mem_union] at hj
          rcases hj with h1 | h2 | h3
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨⟨l, by omega⟩, Finset.mem_univ _, rfl⟩
          · rcases Finset.mem_image.mp (cL.2 h2) with ⟨a, _, rfl⟩
            exact Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩
          · rcases Finset.mem_image.mp (cR.2 h3) with ⟨b, _, rfl⟩
            exact Finset.mem_image.mpr ⟨⟨l + b.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩
termination_by k => k
decreasing_by
  all_goals omega

/-- Balanced CNOT fanout tree: copies bit `ws 0` into all `k ≥ 1` wires `ws 0, …, ws (k - 1)`
(assuming `ws 1, …, ws (k - 1)` start at `false`) in depth at most `⌈log₂ k⌉`. -/
noncomputable def fanoutTree {m : ℕ} (k : ℕ) (ws : Fin k ↪ Fin m) : LayeredCircuit m :=
  (fanoutTreeAux k ws).1

theorem wireSet_fanoutTree_subset {m : ℕ} (k : ℕ) (ws : Fin k ↪ Fin m) :
    (fanoutTree k ws).wireSet ⊆ Finset.univ.image ws :=
  (fanoutTreeAux k ws).2

theorem depth_fanoutTree_le {m : ℕ} (k : ℕ) (ws : Fin k ↪ Fin m) :
    (fanoutTree k ws).depth ≤ Nat.clog 2 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    unfold fanoutTree
    rw [fanoutTreeAux]
    split_ifs with hk
    · simp
    · simp only [LayeredCircuit.depth_seq, depth_cnotGate, LayeredCircuit.depth_par]
      have hL := ih ((k + 1) / 2) (by omega)
        ⟨fun i ↦ ws ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (ws.injective h))⟩
      have hR := ih (k - (k + 1) / 2) (by omega)
        ⟨fun i ↦ ws ⟨(k + 1) / 2 + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (ws.injective h); exact Fin.ext (by omega)⟩
      have hclog : Nat.clog 2 k = Nat.clog 2 ((k + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by decide) (by omega)
      have hmono : Nat.clog 2 (k - (k + 1) / 2) ≤ Nat.clog 2 ((k + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      unfold fanoutTree at hL hR
      omega

/-- Exact basis action of `fanoutTree`: when `ws 1, …, ws (k - 1)` start at `false`, every wire
`ws i` receives `x (ws 0)` while all other wires remain unchanged. -/
theorem eval_fanoutTree_ket {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (ws : Fin k ↪ Fin m)
    (x : Fin m → Bool) (hclean : ∀ i : Fin k, i.val ≠ 0 → x (ws i) = false) :
    (fanoutTree k ws).eval (ket x) =
      ket (fun j ↦ if ∃ i, ws i = j then x (ws ⟨0, hk⟩) else x j) := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    unfold fanoutTree
    rw [fanoutTreeAux]
    split_ifs with hk1
    · simp only [LayeredCircuit.eval_empty]
      congr 1
      funext j
      split_ifs with hj
      · rcases hj with ⟨i, rfl⟩
        have hi_lt := i.isLt
        have hi0 : i = ⟨0, hk⟩ := Fin.ext (by omega)
        rw [hi0]
      · rfl
    · set l := (k + 1) / 2
      set r := k - l
      let wsL : Fin l ↪ Fin m :=
        ⟨fun i ↦ ws ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (ws.injective h))⟩
      let wsR : Fin r ↪ Fin m :=
        ⟨fun i ↦ ws ⟨l + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (ws.injective h); exact Fin.ext (by omega)⟩
      simp only [LayeredCircuit.eval_seq, LayeredCircuit.eval_par, eval_cnotGate_ket]
      set x₁ := Function.update x (ws ⟨l, by omega⟩) (x (ws ⟨l, by omega⟩) ^^ x (ws ⟨0, by omega⟩))
      have hx1_l : x₁ (ws ⟨l, by omega⟩) = x (ws ⟨0, hk⟩) := by
        have hcl : x (ws ⟨l, by omega⟩) = false := hclean ⟨l, by omega⟩ (show l ≠ 0 by omega)
        simp [x₁, hcl]
      have hx1_0 : x₁ (ws ⟨0, hk⟩) = x (ws ⟨0, hk⟩) := by
        have hne : ws ⟨0, hk⟩ ≠ ws ⟨l, by omega⟩ := fun h ↦ by
          have := Fin.mk.inj (ws.injective h); omega
        simp [x₁, Function.update_of_ne hne]
      have hcleanL : ∀ i : Fin l, i.val ≠ 0 → x₁ (wsL i) = false := by
        intro i hi
        have hne : wsL i ≠ ws ⟨l, by omega⟩ := fun h ↦ by
          have := Fin.mk.inj (ws.injective h); omega
        simp only [x₁, Function.update_of_ne hne]
        exact hclean ⟨i.val, by omega⟩ hi
      have hL := ih l (by omega) (by omega) wsL x₁ hcleanL
      unfold fanoutTree at hL
      rw [hL]
      set x₂ := fun j ↦ if ∃ i, wsL i = j then x₁ (wsL ⟨0, by omega⟩) else x₁ j
      have hx2_r0 : x₂ (wsR ⟨0, by omega⟩) = x (ws ⟨0, hk⟩) := by
        have hnotL : ¬∃ i, wsL i = wsR ⟨0, by omega⟩ := by
          rintro ⟨i, hi⟩
          have := Fin.mk.inj (ws.injective hi); omega
        simp only [x₂, hnotL, ↓reduceIte]
        have hidx : wsR ⟨0, by omega⟩ = ws ⟨l, by omega⟩ := by
          change ws ⟨l + 0, _⟩ = ws ⟨l, _⟩; congr 1
        rw [hidx]
        exact hx1_l
      have hcleanR : ∀ i : Fin r, i.val ≠ 0 → x₂ (wsR i) = false := by
        intro i hi
        have hnotL : ¬∃ a, wsL a = wsR i := by
          rintro ⟨a, ha⟩
          have := Fin.mk.inj (ws.injective ha); omega
        have hne_l : wsR i ≠ ws ⟨l, by omega⟩ := fun h ↦ by
          have := Fin.mk.inj (ws.injective h); omega
        simp only [x₂, hnotL, ↓reduceIte, x₁, Function.update_of_ne hne_l]
        exact hclean ⟨l + i.val, by omega⟩ (show l + i.val ≠ 0 by omega)
      have hR := ih r (by omega) (by omega) wsR x₂ hcleanR
      unfold fanoutTree at hR
      rw [hR]
      congr 1
      funext j
      by_cases hjR : ∃ i, wsR i = j
      · rcases hjR with ⟨i, rfl⟩
        have hj : ∃ a, ws a = wsR i := ⟨⟨l + i.val, by omega⟩, rfl⟩
        simp only [hj, ↓reduceIte, show ∃ a, wsR a = wsR i from ⟨i, rfl⟩, hx2_r0]
      · simp only [hjR, ↓reduceIte, x₂]
        by_cases hjL : ∃ i, wsL i = j
        · rcases hjL with ⟨i, rfl⟩
          have hj : ∃ a, ws a = wsL i := ⟨⟨i.val, by omega⟩, rfl⟩
          simp only [hj, ↓reduceIte, show ∃ a, wsL a = wsL i from ⟨i, rfl⟩]
          exact hx1_0
        · have hj : ¬∃ a, ws a = j := by
            rintro ⟨a, rfl⟩
            by_cases hal : a.val < l
            · exact hjL ⟨⟨a.val, hal⟩, rfl⟩
            · refine hjR ⟨⟨a.val - l, by omega⟩, ?_⟩
              change ws ⟨l + (a.val - l), _⟩ = ws a
              congr 1
              exact Fin.ext (by dsimp; omega)
          have hne_l : j ≠ ws ⟨l, by omega⟩ := fun h ↦ hj ⟨⟨l, by omega⟩, h.symm⟩
          simp [hj, hjL, x₁, Function.update_of_ne hne_l]

/-! ### Balanced Read-Only Toffoli AND-Tree -/

/-- Output wire of the balanced binary AND-tree on `k ≥ 1` input wires `xs` and `k - 1` clean
ancillas `anc`. -/
@[expose] def andTreeOut {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (xs : Fin k ↪ Fin m)
    (anc : Fin (k - 1) ↪ Fin m) : Fin m :=
  if hk1 : k ≤ 1 then xs ⟨0, hk⟩ else anc ⟨k - 2, by omega⟩

theorem mem_andTreeOut {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (xs : Fin k ↪ Fin m)
    (anc : Fin (k - 1) ↪ Fin m) :
    andTreeOut k hk xs anc ∈ Finset.univ.image xs ∪ Finset.univ.image anc := by
  unfold andTreeOut
  split_ifs
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, rfl⟩)

/-- Internal helper constructing the balanced read-only Toffoli AND-tree with its wire-set bound. -/
private noncomputable def andTreeAux {m : ℕ} :
    (k : ℕ) → (hk : 1 ≤ k) → (xs : Fin k ↪ Fin m) → (anc : Fin (k - 1) ↪ Fin m) →
    (hdisj : Disjoint (Finset.univ.image xs) (Finset.univ.image anc)) →
    { C : LayeredCircuit m // C.wireSet ⊆ Finset.univ.image xs ∪ Finset.univ.image anc }
  | k, hk, xs, anc, hdisj =>
    if hk1 : k ≤ 1 then
      ⟨LayeredCircuit.empty m, Finset.empty_subset _⟩
    else
      let l := (k + 1) / 2
      let r := k - l
      let xsL : Fin l ↪ Fin m :=
        ⟨fun i ↦ xs ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (xs.injective h))⟩
      let xsR : Fin r ↪ Fin m :=
        ⟨fun i ↦ xs ⟨l + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (xs.injective h); exact Fin.ext (by omega)⟩
      let ancL : Fin (l - 1) ↪ Fin m :=
        ⟨fun i ↦ anc ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (anc.injective h))⟩
      let ancR : Fin (r - 1) ↪ Fin m :=
        ⟨fun i ↦ anc ⟨(l - 1) + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (anc.injective h); exact Fin.ext (by omega)⟩
      have hdisjL : Disjoint (Finset.univ.image xsL) (Finset.univ.image ancL) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rcases Finset.mem_image.mp hj1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hj2 with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, hb⟩)
      have hdisjR : Disjoint (Finset.univ.image xsR) (Finset.univ.image ancR) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rcases Finset.mem_image.mp hj1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hj2 with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨l + a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨(l - 1) + b.val, by omega⟩, Finset.mem_univ _, hb⟩)
      let cL := andTreeAux l (by omega) xsL ancL hdisjL
      let cR := andTreeAux r (by omega) xsR ancR hdisjR
      have hdisjLR : Disjoint (Finset.univ.image xsL ∪ Finset.univ.image ancL)
          (Finset.univ.image xsR ∪ Finset.univ.image ancR) := by
        refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
        rw [Finset.mem_union] at hj1 hj2
        rcases hj1 with h1 | h1 <;> rcases hj2 with h2 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
          have := Fin.mk.inj (xs.injective hb); omega
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨(l - 1) + b.val, by omega⟩, Finset.mem_univ _, hb⟩)
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨l + b.val, by omega⟩, Finset.mem_univ _, hb⟩)
            (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
          have := Fin.mk.inj (anc.injective hb); omega
      have hdisjC : Disjoint cL.1.wireSet cR.1.wireSet :=
        Disjoint.mono cL.2 cR.2 hdisjLR
      let outL := andTreeOut l (by omega) xsL ancL
      let outR := andTreeOut r (by omega) xsR ancR
      let root := anc ⟨k - 2, by omega⟩
      have hLR_ne : outL ≠ outR := by
        intro heq
        have hmL : outL ∈ Finset.univ.image xsL ∪ Finset.univ.image ancL :=
          mem_andTreeOut l (by omega) xsL ancL
        have hmR : outR ∈ Finset.univ.image xsR ∪ Finset.univ.image ancR :=
          mem_andTreeOut r (by omega) xsR ancR
        rw [← heq] at hmR
        exact Finset.disjoint_left.mp hdisjLR hmL hmR
      have hL_root : outL ≠ root := by
        intro heq
        have hm : outL ∈ Finset.univ.image xsL ∪ Finset.univ.image ancL :=
          mem_andTreeOut l (by omega) xsL ancL
        rw [heq, Finset.mem_union] at hm
        rcases hm with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ha⟩)
            (Finset.mem_image.mpr ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, rfl⟩)
        · rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
          have := Fin.mk.inj (anc.injective hb); omega
      have hR_root : outR ≠ root := by
        intro heq
        have hm : outR ∈ Finset.univ.image xsR ∪ Finset.univ.image ancR :=
          mem_andTreeOut r (by omega) xsR ancR
        rw [heq, Finset.mem_union] at hm
        rcases hm with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨l + a.val, by omega⟩, Finset.mem_univ _, ha⟩)
            (Finset.mem_image.mpr ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, rfl⟩)
        · rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
          have := Fin.mk.inj (anc.injective hb); omega
      have hsubL : Finset.univ.image xsL ∪ Finset.univ.image ancL ⊆
          Finset.univ.image xs ∪ Finset.univ.image anc := by
        intro j hj
        rw [Finset.mem_union] at hj ⊢
        rcases hj with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          exact Or.inl (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        · rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
          exact Or.inr (Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hsubR : Finset.univ.image xsR ∪ Finset.univ.image ancR ⊆
          Finset.univ.image xs ∪ Finset.univ.image anc := by
        intro j hj
        rw [Finset.mem_union] at hj ⊢
        rcases hj with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
          exact Or.inl (Finset.mem_image.mpr ⟨⟨l + a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        · rcases Finset.mem_image.mp h2 with ⟨b, _, rfl⟩
          exact Or.inr (Finset.mem_image.mpr ⟨⟨(l - 1) + b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      ⟨LayeredCircuit.seq (LayeredCircuit.par cL.1 cR.1 hdisjC)
        (toffoliGate outL outR root hLR_ne hL_root hR_root), by
          intro j hj
          rw [LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_par, wireSet_toffoliGate,
            Finset.mem_union, Finset.mem_union] at hj
          rcases hj with (h1 | h2) | h3
          · exact hsubL (cL.2 h1)
          · exact hsubR (cR.2 h2)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
            rcases h3 with rfl | rfl | rfl
            · exact hsubL (mem_andTreeOut l (by omega) xsL ancL)
            · exact hsubR (mem_andTreeOut r (by omega) xsR ancR)
            · exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, rfl⟩)⟩
termination_by k => k
decreasing_by
  all_goals omega

/-- Balanced read-only Toffoli AND-tree on `k ≥ 1` inputs `xs` and `k - 1` clean ancillas `anc`. -/
noncomputable def andTree {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (xs : Fin k ↪ Fin m)
    (anc : Fin (k - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image xs) (Finset.univ.image anc)) : LayeredCircuit m :=
  (andTreeAux k hk xs anc hdisj).1

theorem wireSet_andTree_subset {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (xs : Fin k ↪ Fin m)
    (anc : Fin (k - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image xs) (Finset.univ.image anc)) :
    (andTree k hk xs anc hdisj).wireSet ⊆ Finset.univ.image xs ∪ Finset.univ.image anc :=
  (andTreeAux k hk xs anc hdisj).2

theorem depth_andTree_le {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (xs : Fin k ↪ Fin m)
    (anc : Fin (k - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image xs) (Finset.univ.image anc)) :
    (andTree k hk xs anc hdisj).depth ≤ Nat.clog 2 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    unfold andTree
    rw [andTreeAux]
    split_ifs with hk1
    · simp
    · simp only [LayeredCircuit.depth_seq, LayeredCircuit.depth_par, depth_toffoliGate]
      have hL := ih ((k + 1) / 2) (by omega) (by omega)
        ⟨fun i ↦ xs ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (xs.injective h))⟩
        ⟨fun i ↦ anc ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (anc.injective h))⟩
        (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rcases Finset.mem_image.mp hj1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hj2 with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, hb⟩))
      have hR := ih (k - (k + 1) / 2) (by omega) (by omega)
        ⟨fun i ↦ xs ⟨(k + 1) / 2 + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (xs.injective h); exact Fin.ext (by omega)⟩
        ⟨fun i ↦ anc ⟨((k + 1) / 2 - 1) + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (anc.injective h); exact Fin.ext (by omega)⟩
        (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rcases Finset.mem_image.mp hj1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hj2 with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨(k + 1) / 2 + a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨((k + 1) / 2 - 1) + b.val, by omega⟩, Finset.mem_univ _, hb⟩))
      have hclog : Nat.clog 2 k = Nat.clog 2 ((k + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by decide) (by omega)
      have hmono : Nat.clog 2 (k - (k + 1) / 2) ≤ Nat.clog 2 ((k + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      unfold andTree at hL hR
      omega

/-- Exact basis action of `andTree`: preserves every wire outside `anc` (leaving all inputs `xs`
untouched) and writes `decide (∀ i, x (xs i) = true)` onto `andTreeOut k hk xs anc`. -/
theorem eval_andTree_ket {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (xs : Fin k ↪ Fin m)
    (anc : Fin (k - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image xs) (Finset.univ.image anc))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (k - 1), x (anc i) = false) :
    ∃ y : Fin m → Bool,
      (andTree k hk xs anc hdisj).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image anc → y j = x j) ∧
      y (andTreeOut k hk xs anc) = decide (∀ i : Fin k, x (xs i) = true) := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    unfold andTree
    rw [andTreeAux]
    split_ifs with hk1
    · refine ⟨x, by simp, fun _ _ ↦ rfl, ?_⟩
      simp only [andTreeOut, hk1, ↓reduceDIte]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h i ↦ by have := i.isLt; have : i = ⟨0, hk⟩ := Fin.ext (by omega); rwa [this],
        fun h ↦ h ⟨0, hk⟩⟩
    · set l := (k + 1) / 2
      set r := k - l
      let xsL : Fin l ↪ Fin m :=
        ⟨fun i ↦ xs ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (xs.injective h))⟩
      let xsR : Fin r ↪ Fin m :=
        ⟨fun i ↦ xs ⟨l + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (xs.injective h); exact Fin.ext (by omega)⟩
      let ancL : Fin (l - 1) ↪ Fin m :=
        ⟨fun i ↦ anc ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj (anc.injective h))⟩
      let ancR : Fin (r - 1) ↪ Fin m :=
        ⟨fun i ↦ anc ⟨(l - 1) + i.val, by omega⟩, fun a b h ↦ by
          have := Fin.mk.inj (anc.injective h); exact Fin.ext (by omega)⟩
      have hdisjL : Disjoint (Finset.univ.image xsL) (Finset.univ.image ancL) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rcases Finset.mem_image.mp hj1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hj2 with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, hb⟩)
      have hdisjR : Disjoint (Finset.univ.image xsR) (Finset.univ.image ancR) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rcases Finset.mem_image.mp hj1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hj2 with ⟨b, _, hb⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨l + a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨(l - 1) + b.val, by omega⟩, Finset.mem_univ _, hb⟩)
      obtain ⟨y₁, hy1_eval, hy1_off, hy1_out⟩ :=
        ih l (by omega) (by omega) xsL ancL hdisjL x (fun i ↦ hclean ⟨i.val, by omega⟩)
      have hcleanR : ∀ i : Fin (r - 1), y₁ (ancR i) = false := by
        intro i
        have hnotL : ancR i ∉ Finset.univ.image ancL := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
          have := Fin.mk.inj (anc.injective ha); omega
        rw [hy1_off _ hnotL]
        exact hclean ⟨(l - 1) + i.val, by omega⟩
      obtain ⟨y₂, hy2_eval, hy2_off, hy2_out⟩ :=
        ih r (by omega) (by omega) xsR ancR hdisjR y₁ hcleanR
      have hy1_xsR : ∀ i : Fin r, y₁ (xsR i) = x (xsR i) := fun i ↦ by
        apply hy1_off
        intro hm; rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_image.mpr ⟨⟨l + i.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ha⟩)
      have houtL_notR : andTreeOut l (by omega) xsL ancL ∉ Finset.univ.image ancR := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩
        have hmem := mem_andTreeOut l (by omega) xsL ancL
        rw [← hb, Finset.mem_union] at hmem
        rcases hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ha⟩)
            (Finset.mem_image.mpr ⟨⟨(l - 1) + b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        · rcases Finset.mem_image.mp h2 with ⟨a, _, ha⟩
          have := Fin.mk.inj (anc.injective ha); omega
      have hroot_notL : anc ⟨k - 2, by omega⟩ ∉ Finset.univ.image ancL := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
        have := Fin.mk.inj (anc.injective ha); omega
      have hroot_notR : anc ⟨k - 2, by omega⟩ ∉ Finset.univ.image ancR := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩
        have := Fin.mk.inj (anc.injective hb); omega
      set y := Function.update y₂ (anc ⟨k - 2, by omega⟩)
        (y₂ (anc ⟨k - 2, by omega⟩) ^^
          (y₂ (andTreeOut l (by omega) xsL ancL) && y₂ (andTreeOut r (by omega) xsR ancR)))
      refine ⟨y, ?_, ?_, ?_⟩
      · simp only [LayeredCircuit.eval_seq, LayeredCircuit.eval_par]
        unfold andTree at hy1_eval hy2_eval
        rw [hy1_eval, hy2_eval, eval_toffoliGate_ket]
      · intro j hj
        have hj_root : j ≠ anc ⟨k - 2, by omega⟩ := fun h ↦
          hj (Finset.mem_image.mpr ⟨⟨k - 2, by omega⟩, Finset.mem_univ _, h.symm⟩)
        have hj_notR : j ∉ Finset.univ.image ancR := fun hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨b, _, rfl⟩
          exact hj (Finset.mem_image.mpr ⟨⟨(l - 1) + b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        have hj_notL : j ∉ Finset.univ.image ancL := fun hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩
          exact hj (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        rw [show y j = y₂ j from Function.update_of_ne hj_root _ _, hy2_off j hj_notR,
          hy1_off j hj_notL]
      · have hout_eq : andTreeOut k hk xs anc = anc ⟨k - 2, by omega⟩ := by
          simp [andTreeOut, hk1]
        rw [hout_eq]
        simp only [y, Function.update_self]
        rw [hy2_off _ hroot_notR, hy1_off _ hroot_notL, hclean ⟨k - 2, by omega⟩,
          Bool.false_xor, hy2_off _ houtL_notR, hy1_out, hy2_out]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, hy1_xsR]
        constructor
        · rintro ⟨hL, hR⟩ i
          by_cases hil : i.val < l
          · exact hL ⟨i.val, hil⟩
          · have hR_i := hR ⟨i.val - l, by omega⟩
            have hxs : xsR ⟨i.val - l, by omega⟩ = xs i := by
              change xs ⟨l + (i.val - l), _⟩ = xs i
              congr 1
              exact Fin.ext (by dsimp; omega)
            rwa [hxs] at hR_i
        · intro h
          exact ⟨fun i ↦ h ⟨i.val, by omega⟩, fun i ↦ h ⟨l + i.val, by omega⟩⟩

/-! ### The `p`-Qubit Grover Diffuser (`main.tex:448, 543`) -/

/-- **The `p`-qubit Grover diffuser circuit** (`main.tex:448, 543`):
`H^{\otimes p} · X^{\otimes p} · (andTree · Z · andTree†) · X^{\otimes p} · (-I) · H^{\otimes p}`
using `p` index wires `ws` and `p - 1` clean ancillas `anc`, with exact depth
`≤ 2 ⌈log₂ p⌉ + 9 = O(log log n)`. -/
noncomputable def diffuserCircuit {m p : ℕ} (hp : 1 ≤ p) (ws : Fin p ↪ Fin m)
    (anc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image ws) (Finset.univ.image anc)) : LayeredCircuit m :=
  let tree := andTree p hp ws anc hdisj
  let out := andTreeOut p hp ws anc
  let refl0 := LayeredCircuit.seq (parX ws)
    (LayeredCircuit.seq
      (LayeredCircuit.seq tree (LayeredCircuit.seq (zGate out) tree.inv))
      (LayeredCircuit.seq (parX ws) (negIdGate (ws ⟨0, hp⟩))))
  LayeredCircuit.seq (parH ws) (LayeredCircuit.seq refl0 (parH ws))

theorem depth_diffuserCircuit_le {m p : ℕ} (hp : 1 ≤ p) (ws : Fin p ↪ Fin m)
    (anc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image ws) (Finset.univ.image anc)) :
    (diffuserCircuit hp ws anc hdisj).depth ≤ 2 * Nat.clog 2 p + 9 := by
  simp only [diffuserCircuit, LayeredCircuit.depth_seq, LayeredCircuit.depth_inv, depth_zGate,
    depth_negIdGate]
  have hH := depth_parH_le ws
  have hX := depth_parX_le ws
  have hT := depth_andTree_le p hp ws anc hdisj
  omega

theorem wireSet_diffuserCircuit_subset {m p : ℕ} (hp : 1 ≤ p) (ws : Fin p ↪ Fin m)
    (anc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image ws) (Finset.univ.image anc)) :
    (diffuserCircuit hp ws anc hdisj).wireSet ⊆ Finset.univ.image ws ∪ Finset.univ.image anc := by
  intro j hj
  simp only [diffuserCircuit, LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_inv,
    wireSet_parH, wireSet_parX, wireSet_zGate, wireSet_negIdGate, Finset.mem_union,
    Finset.mem_singleton, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_left _ h
  · exact wireSet_andTree_subset p hp ws anc hdisj h
  · rw [h]; exact mem_andTreeOut p hp ws anc
  · exact wireSet_andTree_subset p hp ws anc hdisj h
  · exact Finset.mem_union_left _ h
  · rw [h]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hp⟩, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_left _ h

/-- Exact matrix action of `diffuserCircuit` on any basis state `|x⟩` whose ancillas are `false`:
on the `ws` register it acts as `2 |+^p⟩⟨+^p| - I`, while preserving all other wires. -/
theorem eval_diffuserCircuit_ket_apply {m p : ℕ} (hp : 1 ≤ p) (ws : Fin p ↪ Fin m)
    (anc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image ws) (Finset.univ.image anc))
    (x z : Fin m → Bool) (hclean : ∀ i : Fin (p - 1), x (anc i) = false) :
    ((diffuserCircuit hp ws anc hdisj).eval (ket x)).ofLp z =
      if ∀ j, (¬∃ i, ws i = j) → z j = x j then
        2 * ((2 ^ p : ℕ) : ℂ)⁻¹ - (if z = x then 1 else 0)
      else 0 := by
  classical
  set tree := andTree p hp ws anc hdisj
  set out := andTreeOut p hp ws anc
  set refl0 := LayeredCircuit.seq (parX ws)
    (LayeredCircuit.seq
      (LayeredCircuit.seq tree (LayeredCircuit.seq (zGate out) tree.inv))
      (LayeredCircuit.seq (parX ws) (negIdGate (ws ⟨0, hp⟩))))
  have hrefl0 : ∀ y : Fin m → Bool, (∀ i : Fin (p - 1), y (anc i) = false) →
      refl0.eval (ket y) = (if ∀ i : Fin p, y (ws i) = false then (1 : ℂ) else -1) • ket y := by
    intro y hyc
    set y' := fun j ↦ if ∃ i, ws i = j then !y j else y j
    have hy'c : ∀ i : Fin (p - 1), y' (anc i) = false := fun i ↦ by
      have hnot : ¬∃ a, ws a = anc i := by
        rintro ⟨a, ha⟩
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp [y', hnot, hyc i]
    obtain ⟨w, hw_eval, _, hw_out⟩ := eval_andTree_ket p hp ws anc hdisj y' hy'c
    have hy'' : (fun j ↦ if ∃ i, ws i = j then !y' j else y' j) = y := by
      funext j; simp only [y']; split_ifs <;> simp
    have hcond : (∀ i : Fin p, y' (ws i) = true) ↔ (∀ i : Fin p, y (ws i) = false) :=
      forall_congr' fun i ↦ by simp [y']
    have hparX_y : (parX ws).eval (ket y) = ket y' := eval_parX_ket ws y
    simp only [refl0, LayeredCircuit.eval_seq]
    rw [hparX_y, hw_eval, eval_zGate_ket, map_smul, hw_out, ← hw_eval,
      LayeredCircuit.eval_inv_eval, map_smul, eval_parX_ket, hy'', map_smul, eval_negIdGate_ket,
      smul_smul]
    by_cases hall : ∀ i : Fin p, y (ws i) = false
    · have h1 : decide (∀ i : Fin p, y' (ws i) = true) = true := decide_eq_true (hcond.mpr hall)
      simp [hall, h1]
    · have h0 : decide (∀ i : Fin p, y' (ws i) = true) = false :=
        decide_eq_false (fun h ↦ hall (hcond.mp h))
      simp [hall, h0]
  set x0 : Fin m → Bool := fun j ↦ if ∃ i, ws i = j then false else x j
  have hparH_refl : refl0.eval ((parH ws).eval (ket x)) =
      (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) • ket x0 - (parH ws).eval (ket x) := by
    rw [← sum_smul_ket ((parH ws).eval (ket x)), map_sum]
    have hterm : ∀ y : Fin m → Bool,
        refl0.eval (((parH ws).eval (ket x)).ofLp y • ket y) =
          (if y = x0 then (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) • ket x0 else 0) -
            ((parH ws).eval (ket x)).ofLp y • ket y := by
      intro y
      rw [map_smul]
      by_cases hoff : ∀ j, (¬∃ i, ws i = j) → y j = x j
      · have hyc : ∀ i : Fin (p - 1), y (anc i) = false := fun i ↦ by
          have hnot : ¬∃ a, ws a = anc i := by
            rintro ⟨a, ha⟩
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          rw [hoff (anc i) hnot, hclean i]
        rw [hrefl0 y hyc]
        have hyx0 : (∀ i : Fin p, y (ws i) = false) ↔ y = x0 := by
          constructor
          · intro h; funext j
            by_cases hj : ∃ i, ws i = j
            · rcases hj with ⟨i, rfl⟩; simp [x0, h i]
            · simp [x0, hj, hoff j hj]
          · rintro rfl i; simp [x0]
        by_cases h0 : y = x0
        · subst h0
          have hall : ∀ i : Fin p, x0 (ws i) = false := fun i ↦ by simp [x0]
          have hamp : ((parH ws).eval (ket x)).ofLp x0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p := by
            rw [eval_parH_ket_apply]
            simp [x0]
          simp only [eq_true hall, ↓reduceIte, hamp, one_smul]
          rw [two_mul, add_smul, add_sub_cancel_right]
        · have hnotall : ¬∀ i : Fin p, y (ws i) = false := fun h ↦ h0 (hyx0.mp h)
          simp only [eq_false hnotall, h0, ↓reduceIte, zero_sub, neg_smul, one_smul, smul_neg]
      · have hamp : ((parH ws).eval (ket x)).ofLp y = 0 := by
          rw [eval_parH_ket_apply]; simp only [eq_false hoff, ↓reduceIte]
        have hne : y ≠ x0 := by
          intro h; apply hoff; intro j hj; rw [h]; simp [x0, hj]
        simp [hamp, hne]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sum_smul_ket]
  have hparH_inv : (parH ws).eval ((parH ws).eval (ket x)) = ket x := by
    have hlist : ∀ (l : List (Fin m)), l.Nodup → ∀ ψ : Qubits m,
        (LayeredCircuit.seqList (l.map hGate)).eval
          ((LayeredCircuit.seqList (l.map hGate)).eval ψ) = ψ := by
      intro l
      induction l with
      | nil => intro _ ψ; simp
      | cons a l ih =>
        intro hnd ψ
        rw [List.nodup_cons] at hnd
        have hdisj_al :
            Disjoint (hGate a).wireSet (LayeredCircuit.seqList (l.map hGate)).wireSet := by
          rw [wireSet_hGate, Finset.disjoint_singleton_left, LayeredCircuit.mem_wireSet_seqList]
          rintro ⟨C, hC, haC⟩
          rcases List.mem_map.mp hC with ⟨b, hb, rfl⟩
          rw [wireSet_hGate, Finset.mem_singleton] at haC
          exact hnd.1 (haC ▸ hb)
        have hself_a : ∀ φ, (hGate a).eval ((hGate a).eval φ) = φ := fun φ ↦ by
          simpa [inv_hGate a] using LayeredCircuit.eval_inv_eval (hGate a) φ
        simp only [List.map_cons, LayeredCircuit.seqList_cons, LayeredCircuit.eval_seq]
        rw [LayeredCircuit.eval_comm_of_disjoint hdisj_al, ih hnd.2, hself_a]
    rw [parH, LayeredCircuit.eval_parList, LayeredCircuit.eval_parList]
    have hmap : List.ofFn (fun i : Fin p ↦ hGate (ws i)) = (List.ofFn ws).map hGate := by
      rw [List.map_ofFn]; rfl
    have hnd : (List.ofFn ws).Nodup := by rw [List.nodup_ofFn]; exact ws.injective
    rw [hmap]
    exact hlist _ hnd (ket x)
  have hdiff : (diffuserCircuit hp ws anc hdisj).eval (ket x) =
      (parH ws).eval (refl0.eval ((parH ws).eval (ket x))) := by
    simp only [diffuserCircuit, LayeredCircuit.eval_seq, refl0, tree, out]
  rw [hdiff, hparH_refl, map_sub, map_smul, hparH_inv, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, eval_parH_ket_apply, ket_apply]
  have hoff_iff : (∀ j, (¬∃ i, ws i = j) → z j = x0 j) ↔ (∀ j, (¬∃ i, ws i = j) → z j = x j) :=
    forall_congr' fun j ↦ imp_congr_right fun hj ↦ by simp [x0, hj]
  rw [if_congr hoff_iff rfl rfl]
  by_cases hoff : ∀ j, (¬∃ i, ws i = j) → z j = x j
  · simp only [eq_true hoff, ↓reduceIte]
    have hprod : (∏ i : Fin p, (if z (ws i) && x0 (ws i) then (-1 : ℂ) else 1)) = 1 := by
      simp [x0]
    rw [hprod, mul_one, mul_assoc, ← mul_pow]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
      norm_num
    rw [hsq, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [eq_false hoff, ↓reduceIte, mul_zero, zero_sub]
    have hne : z ≠ x := fun h ↦ hoff (fun j _ ↦ congrFun h j)
    simp [hne]

end Papers.arxiv_2309_01250
