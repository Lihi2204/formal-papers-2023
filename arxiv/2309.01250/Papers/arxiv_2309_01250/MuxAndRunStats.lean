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

public import Papers.arxiv_2309_01250.Arithmetic
import Mathlib.Tactic.NormNum

/-!
# Multiplexers, Maximum, Character Equality, and the Run-Length Monoid

This module extends `Papers.arxiv_2309_01250.Arithmetic` with the remaining low-depth
reversible primitives used by `FPM` and `SFC` (`arXiv:2309.01250`, Section 4, Table 2):

- `muxCircuit` and `maxCircuit`: read-only `q`-bit multiplexer (`depth ≤ 2 ⌈log₂(q+1)⌉ + 4`) and
  maximum (`depth ≤ 5 * q + 2 ⌈log₂(q+1)⌉ + 5`).
- `eqBitsCircuit`: read-only `w`-bit character equality comparator (`depth ≤ ⌈log₂ w⌉ + 3`).
- `RunStats`: associative run-length monoid `(all1, pref, suff, best)` and the circular run
  equivalence `circ_run_iff_doubled_best_ge` via array doubling.
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum

public section

/-! ### Read-Only `q`-Bit Multiplexer (`muxCircuit`) and Maximum (`maxCircuit`) -/

/-- Single-bit mux gadget (`out := if s then u else v`, leaving `s, u, v` intact, `depth = 4`). -/
private noncomputable def muxBitGadget {m : ℕ} (s u v out : Fin m)
    (hsu : s ≠ u) (hsv : s ≠ v) (hso : s ≠ out) (huo : u ≠ out) (hvo : v ≠ out) :
    LayeredCircuit m :=
  LayeredCircuit.seq (toffoliGate s u out hsu hso huo)
    (LayeredCircuit.seq (xGate s)
      (LayeredCircuit.seq (toffoliGate s v out hsv hso hvo) (xGate s)))

private theorem depth_muxBitGadget {m : ℕ} (s u v out : Fin m)
    (hsu : s ≠ u) (hsv : s ≠ v) (hso : s ≠ out) (huo : u ≠ out) (hvo : v ≠ out) :
    (muxBitGadget s u v out hsu hsv hso huo hvo).depth = 4 := by
  simp [muxBitGadget]

private theorem wireSet_muxBitGadget {m : ℕ} (s u v out : Fin m)
    (hsu : s ≠ u) (hsv : s ≠ v) (hso : s ≠ out) (huo : u ≠ out) (hvo : v ≠ out) :
    (muxBitGadget s u v out hsu hsv hso huo hvo).wireSet = {s, u, v, out} := by
  ext j
  simp only [muxBitGadget, LayeredCircuit.wireSet_seq, wireSet_toffoliGate, wireSet_xGate,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem eval_muxBitGadget_ket {m : ℕ} (s u v out : Fin m)
    (hsu : s ≠ u) (hsv : s ≠ v) (hso : s ≠ out) (huo : u ≠ out) (hvo : v ≠ out)
    (x : Fin m → Bool) :
    (muxBitGadget s u v out hsu hsv hso huo hvo).eval (ket x) =
      ket (Function.update x out (x out ^^ (if x s then x u else x v))) := by
  simp only [muxBitGadget, LayeredCircuit.eval_seq, eval_toffoliGate_ket, eval_xGate_ket]
  congr 1
  funext j
  by_cases hjo : j = out
  · subst j
    simp only [Function.update_self, Function.update_of_ne hso.symm, Function.update_of_ne hso,
      Function.update_of_ne hvo, Function.update_of_ne hsv.symm]
    cases x out <;> cases x s <;> cases x u <;> cases x v <;> rfl
  · by_cases hjs : j = s
    · subst j
      simp [Function.update_of_ne hso]
    · simp [Function.update_of_ne hjo, Function.update_of_ne hjs]

/-- Read-only `q`-bit multiplexer (`depth ≤ 2 ⌈log₂(q+1)⌉ + 4`): copies `u` into clean `out` if
`sel = true`, else copies `v` into `out`, restoring `sel`, `u`, `v`, and all `q` ancillas `anc`. -/
noncomputable def muxCircuit {m q : ℕ} (sel : Fin m) (u v out anc : Fin q ↪ Fin m)
    (hsu : sel ∉ Finset.univ.image u) (hsv : sel ∉ Finset.univ.image v)
    (hso : sel ∉ Finset.univ.image out) (hsa : sel ∉ Finset.univ.image anc)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image anc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image anc))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image anc)) : LayeredCircuit m :=
  let fan := fanoutTree (q + 1) (embCons sel anc hsa)
  let body : List (LayeredCircuit m) := List.ofFn fun i : Fin q ↦
    muxBitGadget (anc i) (u i) (v i) (out i)
      (ne_of_disjoint_image hua i i).symm (ne_of_disjoint_image hva i i).symm
      (ne_of_disjoint_image hoa i i).symm (ne_of_disjoint_image huo i i)
      (ne_of_disjoint_image hvo i i)
  have hdisj : body.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.wireSet c₂.wireSet) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [body, List.getElem_ofFn, wireSet_muxBitGadget]
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    have hne : (⟨i, by simpa [body] using hi⟩ : Fin q) ≠ ⟨j, by simpa [body] using hj⟩ :=
      fun h ↦ by have := Fin.mk.inj h; omega
    rcases hw₁ with rfl | rfl | rfl | rfl <;> rcases hw₂ with h | h | h | h
    · exact hne (anc.injective h)
    · exact ne_of_disjoint_image hua _ _ h.symm
    · exact ne_of_disjoint_image hva _ _ h.symm
    · exact ne_of_disjoint_image hoa _ _ h.symm
    · exact ne_of_disjoint_image hua _ _ h
    · exact hne (u.injective h)
    · exact ne_of_disjoint_image huv _ _ h
    · exact ne_of_disjoint_image huo _ _ h
    · exact ne_of_disjoint_image hva _ _ h
    · exact ne_of_disjoint_image huv _ _ h.symm
    · exact hne (v.injective h)
    · exact ne_of_disjoint_image hvo _ _ h
    · exact ne_of_disjoint_image hoa _ _ h
    · exact ne_of_disjoint_image huo _ _ h.symm
    · exact ne_of_disjoint_image hvo _ _ h.symm
    · exact hne (out.injective h)
  let _ := hsu; let _ := hsv; let _ := hso
  LayeredCircuit.seq fan (LayeredCircuit.seq (LayeredCircuit.parList body hdisj) fan.inv)

theorem depth_muxCircuit_le {m q : ℕ} (sel : Fin m) (u v out anc : Fin q ↪ Fin m)
    (hsu : sel ∉ Finset.univ.image u) (hsv : sel ∉ Finset.univ.image v)
    (hso : sel ∉ Finset.univ.image out) (hsa : sel ∉ Finset.univ.image anc)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image anc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image anc))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image anc)) :
    (muxCircuit sel u v out anc hsu hsv hso hsa huv huo hua hvo hva hoa).depth ≤
      2 * Nat.clog 2 (q + 1) + 4 := by
  simp only [muxCircuit, LayeredCircuit.depth_seq, LayeredCircuit.depth_inv]
  have hfan := depth_fanoutTree_le (q + 1) (embCons sel anc hsa)
  calc _ ≤ Nat.clog 2 (q + 1) + (4 + Nat.clog 2 (q + 1)) :=
        Nat.add_le_add hfan (Nat.add_le_add (LayeredCircuit.depth_parList_le _ _ (d := 4)
          fun C hC ↦ by rcases List.mem_ofFn.mp hC with ⟨i, rfl⟩; simp [depth_muxBitGadget]) hfan)
    _ ≤ 2 * Nat.clog 2 (q + 1) + 4 := by omega

theorem wireSet_muxCircuit_subset {m q : ℕ} (sel : Fin m) (u v out anc : Fin q ↪ Fin m)
    (hsu : sel ∉ Finset.univ.image u) (hsv : sel ∉ Finset.univ.image v)
    (hso : sel ∉ Finset.univ.image out) (hsa : sel ∉ Finset.univ.image anc)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image anc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image anc))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image anc)) :
    (muxCircuit sel u v out anc hsu hsv hso hsa huv huo hua hvo hva hoa).wireSet ⊆
      insert sel (Finset.univ.image u ∪ Finset.univ.image v ∪
        Finset.univ.image out ∪ Finset.univ.image anc) := by
  intro w hw
  simp only [muxCircuit, LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_inv,
    LayeredCircuit.mem_wireSet_parList, Finset.mem_union] at hw
  rcases hw with hfan | (⟨C, hC, hwC⟩ | hfan)
  · have hm := wireSet_fanoutTree_subset (q + 1) (embCons sel anc hsa) hfan
    rw [image_embCons, Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)
  · rcases List.mem_ofFn.mp hC with ⟨i, rfl⟩
    rw [wireSet_muxBitGadget] at hwC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwC
    rcases hwC with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  · have hm := wireSet_fanoutTree_subset (q + 1) (embCons sel anc hsa) hfan
    rw [image_embCons, Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)

/-- Exact basis action of `muxCircuit`: XORs `if x sel then x (u i) else x (v i)` into `out i`
and restores every other wire (including `anc`) to its initial state. -/
theorem eval_muxCircuit_ket {m q : ℕ} (sel : Fin m) (u v out anc : Fin q ↪ Fin m)
    (hsu : sel ∉ Finset.univ.image u) (hsv : sel ∉ Finset.univ.image v)
    (hso : sel ∉ Finset.univ.image out) (hsa : sel ∉ Finset.univ.image anc)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image anc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image anc))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image anc))
    (x : Fin m → Bool) (hcleanA : ∀ i : Fin q, x (anc i) = false) :
    (muxCircuit sel u v out anc hsu hsv hso hsa huv huo hua hvo hva hoa).eval (ket x) =
      ket (fun j ↦ if h : ∃ i : Fin q, out i = j then
        x j ^^ (if x sel then x (u h.choose) else x (v h.choose)) else x j) := by
  let ws := embCons sel anc hsa
  have hcleanW : ∀ i : Fin (q + 1), i.val ≠ 0 → x (ws i) = false := by
    intro i hi
    have hi_eq : ws i = anc ⟨i.val - 1, by omega⟩ := by simp [ws, embCons_apply, hi]
    rw [hi_eq]; exact hcleanA _
  have hfan1 : (fanoutTree (q + 1) ws).eval (ket x) =
      ket (fun j ↦ if ∃ i, ws i = j then x sel else x j) := by
    have h := eval_fanoutTree_ket (q + 1) (Nat.succ_pos q) ws x hcleanW
    rwa [show ws ⟨0, Nat.succ_pos q⟩ = sel from embCons_zero sel anc hsa] at h
  set x₁ : Fin m → Bool := fun j ↦ if ∃ i, ws i = j then x sel else x j
  have hx1_anc : ∀ i : Fin q, x₁ (anc i) = x sel := fun i ↦ by
    have : ∃ a, ws a = anc i := ⟨i.succ, embCons_succ sel anc hsa i⟩
    simp [x₁, this]
  have hx1_u : ∀ i : Fin q, x₁ (u i) = x (u i) := fun i ↦ by
    have hnot : ¬∃ a, ws a = u i := by
      rintro ⟨a, ha⟩
      have hm : u i ∈ Finset.univ.image ws := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
      rw [image_embCons, Finset.mem_insert] at hm
      rcases hm with h | h
      · exact hsu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      · exact Finset.disjoint_left.mp hua (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
    simp [x₁, hnot]
  have hx1_v : ∀ i : Fin q, x₁ (v i) = x (v i) := fun i ↦ by
    have hnot : ¬∃ a, ws a = v i := by
      rintro ⟨a, ha⟩
      have hm : v i ∈ Finset.univ.image ws := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
      rw [image_embCons, Finset.mem_insert] at hm
      rcases hm with h | h
      · exact hsv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      · exact Finset.disjoint_left.mp hva (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
    simp [x₁, hnot]
  have hx1_out : ∀ i : Fin q, x₁ (out i) = x (out i) := fun i ↦ by
    have hnot : ¬∃ a, ws a = out i := by
      rintro ⟨a, ha⟩
      have hm : out i ∈ Finset.univ.image ws := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
      rw [image_embCons, Finset.mem_insert] at hm
      rcases hm with h | h
      · exact hso (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      · exact Finset.disjoint_left.mp hoa (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
    simp [x₁, hnot]
  set y : Fin m → Bool := fun j ↦ if h : ∃ i : Fin q, out i = j then
    x j ^^ (if x sel then x (u h.choose) else x (v h.choose)) else x j
  set y₁ : Fin m → Bool := fun j ↦ if h : ∃ i : Fin q, out i = j then
    x₁ j ^^ (if x sel then x (u h.choose) else x (v h.choose)) else x₁ j
  have hbody : ∀ hdisj, (LayeredCircuit.parList (List.ofFn fun i : Fin q ↦
      muxBitGadget (anc i) (u i) (v i) (out i)
        (ne_of_disjoint_image hua i i).symm (ne_of_disjoint_image hva i i).symm
        (ne_of_disjoint_image hoa i i).symm (ne_of_disjoint_image huo i i)
        (ne_of_disjoint_image hvo i i)) hdisj).eval (ket x₁) = ket y₁ := by
    intro hdisj
    rw [LayeredCircuit.eval_parList]
    have hseq : ∀ (l : List (Fin q)), l.Nodup → ∀ (z : Fin m → Bool),
        (∀ i ∈ l, z (anc i) = x sel ∧ z (u i) = x (u i) ∧ z (v i) = x (v i)) →
        (LayeredCircuit.seqList (l.map fun i ↦
          muxBitGadget (anc i) (u i) (v i) (out i)
            (ne_of_disjoint_image hua i i).symm (ne_of_disjoint_image hva i i).symm
            (ne_of_disjoint_image hoa i i).symm (ne_of_disjoint_image huo i i)
            (ne_of_disjoint_image hvo i i))).eval (ket z) =
        ket (fun j ↦ if h : ∃ i ∈ l, out i = j then
          z j ^^ (if x sel then x (u h.choose) else x (v h.choose)) else z j) := by
      intro l
      induction l with
      | nil => intro _ z _; simp
      | cons i l ih =>
        intro hnd z hz
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, LayeredCircuit.seqList_cons, LayeredCircuit.eval_seq,
          eval_muxBitGadget_ket]
        obtain ⟨ha_i, hu_i, hv_i⟩ := hz i (List.mem_cons_self ..)
        set z' := Function.update z (out i) (z (out i) ^^ (if z (anc i) then z (u i) else z (v i)))
        have hz' : ∀ a ∈ l, z' (anc a) = x sel ∧ z' (u a) = x (u a) ∧ z' (v a) = x (v a) := by
          intro a ha
          have h1 : anc a ≠ out i := (ne_of_disjoint_image hoa i a).symm
          have h2 : u a ≠ out i := ne_of_disjoint_image huo a i
          have h3 : v a ≠ out i := ne_of_disjoint_image hvo a i
          simpa [z', Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3] using hz a (List.mem_cons_of_mem _ ha)
        rw [ih hnd.2 z' hz']
        congr 1
        funext j
        by_cases hjl : ∃ a ∈ l, out a = j
        · have hcons : ∃ a ∈ i :: l, out a = j := by
            rcases hjl with ⟨a, ha, rfl⟩; exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩
          have hne_i : j ≠ out i := by
            rintro rfl; rcases hjl with ⟨a, ha, hEq⟩
            exact hnd.1 (out.injective hEq ▸ ha)
          have hch : hcons.choose = hjl.choose :=
            out.injective (hcons.choose_spec.2.trans hjl.choose_spec.2.symm)
          simp only [hjl, hcons, ↓reduceDIte, z', Function.update_of_ne hne_i, hch]
        · by_cases hji : out i = j
          · have hcons : ∃ a ∈ i :: l, out a = j := ⟨i, List.mem_cons_self .., hji⟩
            have hch : hcons.choose = i := out.injective (hcons.choose_spec.2.trans hji.symm)
            subst j
            simp only [hjl, hcons, ↓reduceDIte, z', Function.update_self, ha_i, hu_i, hv_i, hch]
          · have hcons : ¬∃ a ∈ i :: l, out a = j := by
              rintro ⟨a, ha, rfl⟩
              rcases List.mem_cons.mp ha with rfl | ha
              · exact hji rfl
              · exact hjl ⟨a, ha, rfl⟩
            simp only [hjl, hcons, ↓reduceDIte, z', Function.update_of_ne (Ne.symm hji)]
    have hmap : (List.ofFn fun i : Fin q ↦
        muxBitGadget (anc i) (u i) (v i) (out i)
          (ne_of_disjoint_image hua i i).symm (ne_of_disjoint_image hva i i).symm
          (ne_of_disjoint_image hoa i i).symm (ne_of_disjoint_image huo i i)
          (ne_of_disjoint_image hvo i i)) =
        (List.finRange q).map (fun i ↦
          muxBitGadget (anc i) (u i) (v i) (out i)
            (ne_of_disjoint_image hua i i).symm (ne_of_disjoint_image hva i i).symm
            (ne_of_disjoint_image hoa i i).symm (ne_of_disjoint_image huo i i)
            (ne_of_disjoint_image hvo i i)) := by
      rw [← List.ofFn_eq_map]
    rw [hmap, hseq (List.finRange q) (List.nodup_finRange q) x₁
      (fun i _ ↦ ⟨hx1_anc i, hx1_u i, hx1_v i⟩)]
    congr 1
    funext j
    by_cases hj : ∃ i : Fin q, out i = j
    · have hj' : ∃ i ∈ List.finRange q, out i = j := by
        rcases hj with ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, rfl⟩
      have hch : hj'.choose = hj.choose :=
        out.injective (hj'.choose_spec.2.trans hj.choose_spec.symm)
      simp only [hj, hj', ↓reduceDIte, y₁, hch]
    · have hj' : ¬∃ i ∈ List.finRange q, out i = j := by
        rintro ⟨i, _, h⟩; exact hj ⟨i, h⟩
      simp only [hj, hj', ↓reduceDIte, y₁]
  have hfan2 : (fanoutTree (q + 1) ws).eval (ket y) = ket y₁ := by
    have hcleanY : ∀ i : Fin (q + 1), i.val ≠ 0 → y (ws i) = false := by
      intro i hi
      have hws : ws i = anc ⟨i.val - 1, by omega⟩ := by simp [ws, embCons_apply, hi]
      rw [hws]
      have hnot : ¬∃ a : Fin q, out a = anc ⟨i.val - 1, by omega⟩ := by
        rintro ⟨a, ha⟩; exact ne_of_disjoint_image hoa a _ ha
      simp [y, hnot, hcleanA]
    have hysel : y sel = x sel := by
      have hnot : ¬∃ a : Fin q, out a = sel := by
        rintro ⟨a, ha⟩; exact hso (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [y, hnot]
    rw [eval_fanoutTree_ket (q + 1) (Nat.succ_pos q) ws y hcleanY]
    congr 1
    funext j
    have hws0 : ws ⟨0, Nat.succ_pos q⟩ = sel := embCons_zero sel anc hsa
    rw [hws0, hysel]
    by_cases hw : ∃ i, ws i = j
    · have hnotO : ¬∃ a : Fin q, out a = j := by
        rintro ⟨a, rfl⟩
        rcases hw with ⟨i, hi⟩
        have hm : out a ∈ Finset.univ.image ws := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        rw [image_embCons, Finset.mem_insert] at hm
        rcases hm with h | h
        · exact hso (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
        · exact Finset.disjoint_left.mp hoa (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
      simp [y₁, x₁, hw, hnotO]
    · by_cases hO : ∃ a : Fin q, out a = j
      · rcases hO with ⟨a, rfl⟩
        simp [y₁, y, hw, x₁]
      · simp [y₁, y, hw, hO, x₁]
  simp only [muxCircuit, LayeredCircuit.eval_seq]
  rw [hfan1, hbody, ← hfan2, LayeredCircuit.eval_inv_eval]

/-- Read-only `q`-bit maximum circuit (`depth ≤ 5 * q + 2 ⌈log₂(q+1)⌉ + 5`): writes
`max (decodeBits u) (decodeBits v)` into clean `out` using `q + 1` comparator carries `carry`
and `q` multiplexer ancillas `muxAnc`. -/
noncomputable def maxCircuit {m q : ℕ} (u v out : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m) (muxAnc : Fin q ↪ Fin m)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (huc : Disjoint (Finset.univ.image u) (Finset.univ.image carry))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image muxAnc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hvc : Disjoint (Finset.univ.image v) (Finset.univ.image carry))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image muxAnc))
    (hoc : Disjoint (Finset.univ.image out) (Finset.univ.image carry))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image muxAnc))
    (hca : Disjoint (Finset.univ.image carry) (Finset.univ.image muxAnc)) : LayeredCircuit m :=
  let sel := carry ⟨q, Nat.lt_succ_self q⟩
  have hsu : sel ∉ Finset.univ.image u := fun hm ↦
    Finset.disjoint_left.mp huc hm (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsv : sel ∉ Finset.univ.image v := fun hm ↦
    Finset.disjoint_left.mp hvc hm (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hso : sel ∉ Finset.univ.image out := fun hm ↦
    Finset.disjoint_left.mp hoc hm (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsa : sel ∉ Finset.univ.image muxAnc := fun hm ↦
    Finset.disjoint_left.mp hca (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
  LayeredCircuit.seq (leCircuit u v carry huv huc hvc)
    (muxCircuit sel v u out muxAnc hsv hsu hso hsa huv.symm hvo hva huo hua hoa)

theorem depth_maxCircuit_le {m q : ℕ} (u v out : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m) (muxAnc : Fin q ↪ Fin m)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (huc : Disjoint (Finset.univ.image u) (Finset.univ.image carry))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image muxAnc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hvc : Disjoint (Finset.univ.image v) (Finset.univ.image carry))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image muxAnc))
    (hoc : Disjoint (Finset.univ.image out) (Finset.univ.image carry))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image muxAnc))
    (hca : Disjoint (Finset.univ.image carry) (Finset.univ.image muxAnc)) :
    (maxCircuit u v out carry muxAnc huv huo huc hua hvo hvc hva hoc hoa hca).depth ≤
      5 * q + 2 * Nat.clog 2 (q + 1) + 5 := by
  simp only [maxCircuit, LayeredCircuit.depth_seq, depth_leCircuit]
  exact le_trans (Nat.add_le_add_left (depth_muxCircuit_le ..) _) (by omega)

theorem wireSet_maxCircuit_subset {m q : ℕ} (u v out : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m) (muxAnc : Fin q ↪ Fin m)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (huc : Disjoint (Finset.univ.image u) (Finset.univ.image carry))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image muxAnc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hvc : Disjoint (Finset.univ.image v) (Finset.univ.image carry))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image muxAnc))
    (hoc : Disjoint (Finset.univ.image out) (Finset.univ.image carry))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image muxAnc))
    (hca : Disjoint (Finset.univ.image carry) (Finset.univ.image muxAnc)) :
    (maxCircuit u v out carry muxAnc huv huo huc hua hvo hvc hva hoc hoa hca).wireSet ⊆
      Finset.univ.image u ∪ Finset.univ.image v ∪ Finset.univ.image out ∪
        Finset.univ.image carry ∪ Finset.univ.image muxAnc := by
  intro j hj
  simp only [maxCircuit, LayeredCircuit.wireSet_seq, Finset.mem_union] at hj
  rcases hj with h1 | h2
  · have hm := wireSet_leCircuit_subset u v carry huv huc hvc h1
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inr h)
  · have hm := wireSet_muxCircuit_subset (carry ⟨q, Nat.lt_succ_self q⟩) v u out muxAnc
      _ _ _ _ huv.symm hvo hva huo hua hoa h2
    simp only [Finset.mem_insert, Finset.mem_union] at hm ⊢
    rcases hm with rfl | (((h | h) | h) | h)
    · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h

/-- Exact basis action of `maxCircuit`: writes `max (decodeBits u) (decodeBits v)` into `out`
while preserving `u`, `v`, `muxAnc`, and all external wires. -/
theorem eval_maxCircuit_ket {m q : ℕ} (u v out : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m) (muxAnc : Fin q ↪ Fin m)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (huc : Disjoint (Finset.univ.image u) (Finset.univ.image carry))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image muxAnc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hvc : Disjoint (Finset.univ.image v) (Finset.univ.image carry))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image muxAnc))
    (hoc : Disjoint (Finset.univ.image out) (Finset.univ.image carry))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image muxAnc))
    (hca : Disjoint (Finset.univ.image carry) (Finset.univ.image muxAnc))
    (x : Fin m → Bool)
    (hcleanO : ∀ i : Fin q, x (out i) = false)
    (hcleanC : ∀ i : Fin (q + 1), x (carry i) = false)
    (hcleanA : ∀ i : Fin q, x (muxAnc i) = false) :
    ∃ y : Fin m → Bool,
      (maxCircuit u v out carry muxAnc huv huo huc hua hvo hvc hva hoc hoa hca).eval (ket x) =
        ket y ∧
      (∀ j, j ∉ Finset.univ.image out → j ∉ Finset.univ.image carry → y j = x j) ∧
      decodeBits (y ∘ out) = max (decodeBits (x ∘ u)) (decodeBits (x ∘ v)) := by
  obtain ⟨y₁, hy1_eval, hy1_off, hy1_le⟩ := eval_leCircuit_ket u v carry huv huc hvc x hcleanC
  have hy1_a : ∀ i : Fin q, y₁ (muxAnc i) = false := fun i ↦ by
    rw [hy1_off _ fun hm ↦ Finset.disjoint_left.mp hca hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hcleanA i]
  have hy1_u : ∀ i : Fin q, y₁ (u i) = x (u i) := fun i ↦
    hy1_off _ fun hm ↦
      Finset.disjoint_left.mp huc (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
  have hy1_v : ∀ i : Fin q, y₁ (v i) = x (v i) := fun i ↦
    hy1_off _ fun hm ↦
      Finset.disjoint_left.mp hvc (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
  have hy1_o : ∀ i : Fin q, y₁ (out i) = false := fun i ↦ by
    rw [hy1_off _ fun hm ↦ Finset.disjoint_left.mp hoc
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm, hcleanO i]
  set y₂ : Fin m → Bool := fun j ↦ if h : ∃ i : Fin q, out i = j then
    y₁ j ^^ (if y₁ (carry ⟨q, Nat.lt_succ_self q⟩) then y₁ (v h.choose) else y₁ (u h.choose))
    else y₁ j
  refine ⟨y₂, ?_, ?_, ?_⟩
  · simp only [maxCircuit, LayeredCircuit.eval_seq, hy1_eval]
    exact eval_muxCircuit_ket _ v u out muxAnc _ _ _ _ huv.symm hvo hva huo hua hoa y₁ hy1_a
  · intro j hjo hjc
    have hnot : ¬∃ i : Fin q, out i = j := by
      rintro ⟨i, rfl⟩; exact hjo (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp only [y₂, hnot, ↓reduceDIte]
    exact hy1_off j hjc
  · have hout_eq : y₂ ∘ out = if decodeBits (x ∘ u) ≤ decodeBits (x ∘ v) then x ∘ v else x ∘ u := by
      funext i
      have hex : ∃ a : Fin q, out a = out i := ⟨i, rfl⟩
      have hch : hex.choose = i := out.injective hex.choose_spec
      simp only [Function.comp_apply, y₂, hex, ↓reduceDIte, hy1_o i, Bool.false_xor, hy1_le, hch,
        hy1_u, hy1_v]
      by_cases hle : decodeBits (x ∘ u) ≤ decodeBits (x ∘ v) <;> simp [hle]
    rw [hout_eq]
    by_cases hle : decodeBits (x ∘ u) ≤ decodeBits (x ∘ v)
    · simp [hle]
    · simp [hle, max_eq_left (Nat.le_of_not_le hle)]

/-! ### Read-Only `w`-Bit Character Equality Circuit (`depth ≤ ⌈log₂ w⌉ + 3`) -/

/-- Single-bit XNOR gadget (`out := !(a ^^ b)`, leaving `a` and `b` unchanged, `depth = 3`). -/
private noncomputable def xnorBitGadget {m : ℕ} (a b out : Fin m)
    (hao : a ≠ out) (hbo : b ≠ out) : LayeredCircuit m :=
  LayeredCircuit.seq (cnotGate a out hao)
    (LayeredCircuit.seq (cnotGate b out hbo) (xGate out))

private theorem depth_xnorBitGadget {m : ℕ} (a b out : Fin m) (hao : a ≠ out) (hbo : b ≠ out) :
    (xnorBitGadget a b out hao hbo).depth = 3 := by
  simp [xnorBitGadget]

private theorem wireSet_xnorBitGadget {m : ℕ} (a b out : Fin m) (hao : a ≠ out) (hbo : b ≠ out) :
    (xnorBitGadget a b out hao hbo).wireSet = {a, b, out} := by
  ext j
  simp only [xnorBitGadget, LayeredCircuit.wireSet_seq, wireSet_cnotGate, wireSet_xGate,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem eval_xnorBitGadget_ket {m : ℕ} (a b out : Fin m) (hao : a ≠ out) (hbo : b ≠ out)
    (x : Fin m → Bool) (hout : x out = false) :
    (xnorBitGadget a b out hao hbo).eval (ket x) =
      ket (Function.update x out (x a == x b)) := by
  simp only [xnorBitGadget, LayeredCircuit.eval_seq, eval_cnotGate_ket, eval_xGate_ket]
  congr 1
  funext j
  by_cases hjo : j = out
  · subst j
    simp only [Function.update_self, Function.update_of_ne hbo, hout]
    cases x a <;> cases x b <;> rfl
  · simp [Function.update_of_ne hjo]

/-- Read-only `w`-bit character equality circuit (`depth ≤ ⌈log₂ w⌉ + 3`): writes
`decide (x ∘ a = x ∘ b)` into `andTreeOut w hw eqAnc treeAnc`, preserving `a`, `b`, and external
wires. -/
noncomputable def eqBitsCircuit {m w : ℕ} (hw : 1 ≤ w) (a b eqAnc : Fin w ↪ Fin m)
    (treeAnc : Fin (w - 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hae : Disjoint (Finset.univ.image a) (Finset.univ.image eqAnc))
    (hbe : Disjoint (Finset.univ.image b) (Finset.univ.image eqAnc))
    (het : Disjoint (Finset.univ.image eqAnc) (Finset.univ.image treeAnc)) : LayeredCircuit m :=
  let layer : List (LayeredCircuit m) := List.ofFn fun i : Fin w ↦
    xnorBitGadget (a i) (b i) (eqAnc i)
      (ne_of_disjoint_image hae i i) (ne_of_disjoint_image hbe i i)
  have hdisj : layer.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.wireSet c₂.wireSet) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [layer, List.getElem_ofFn, wireSet_xnorBitGadget]
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    have hne : (⟨i, by simpa [layer] using hi⟩ : Fin w) ≠ ⟨j, by simpa [layer] using hj⟩ :=
      fun h ↦ by have := Fin.mk.inj h; omega
    rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with h | h | h
    · exact hne (a.injective h)
    · exact ne_of_disjoint_image hab _ _ h
    · exact ne_of_disjoint_image hae _ _ h
    · exact ne_of_disjoint_image hab _ _ h.symm
    · exact hne (b.injective h)
    · exact ne_of_disjoint_image hbe _ _ h
    · exact ne_of_disjoint_image hae _ _ h.symm
    · exact ne_of_disjoint_image hbe _ _ h.symm
    · exact hne (eqAnc.injective h)
  LayeredCircuit.seq (LayeredCircuit.parList layer hdisj) (andTree w hw eqAnc treeAnc het)

theorem depth_eqBitsCircuit_le {m w : ℕ} (hw : 1 ≤ w) (a b eqAnc : Fin w ↪ Fin m)
    (treeAnc : Fin (w - 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hae : Disjoint (Finset.univ.image a) (Finset.univ.image eqAnc))
    (hbe : Disjoint (Finset.univ.image b) (Finset.univ.image eqAnc))
    (het : Disjoint (Finset.univ.image eqAnc) (Finset.univ.image treeAnc)) :
    (eqBitsCircuit hw a b eqAnc treeAnc hab hae hbe het).depth ≤ Nat.clog 2 w + 3 := by
  simp only [eqBitsCircuit, LayeredCircuit.depth_seq]
  have h2 := depth_andTree_le w hw eqAnc treeAnc het
  calc _ ≤ 3 + Nat.clog 2 w :=
        Nat.add_le_add (LayeredCircuit.depth_parList_le _ _ (d := 3) fun C hC ↦ by
          rcases List.mem_ofFn.mp hC with ⟨i, rfl⟩; simp [depth_xnorBitGadget]) h2
    _ ≤ Nat.clog 2 w + 3 := by omega

theorem wireSet_eqBitsCircuit_subset {m w : ℕ} (hw : 1 ≤ w) (a b eqAnc : Fin w ↪ Fin m)
    (treeAnc : Fin (w - 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hae : Disjoint (Finset.univ.image a) (Finset.univ.image eqAnc))
    (hbe : Disjoint (Finset.univ.image b) (Finset.univ.image eqAnc))
    (het : Disjoint (Finset.univ.image eqAnc) (Finset.univ.image treeAnc)) :
    (eqBitsCircuit hw a b eqAnc treeAnc hab hae hbe het).wireSet ⊆
      Finset.univ.image a ∪ Finset.univ.image b ∪
        Finset.univ.image eqAnc ∪ Finset.univ.image treeAnc := by
  intro j hj
  simp only [eqBitsCircuit, LayeredCircuit.wireSet_seq, LayeredCircuit.mem_wireSet_parList,
    Finset.mem_union] at hj
  rcases hj with ⟨C, hC, hjC⟩ | hj
  · rcases List.mem_ofFn.mp hC with ⟨i, rfl⟩
    rw [wireSet_xnorBitGadget] at hjC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjC
    rcases hjC with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · have hm := wireSet_andTree_subset w hw eqAnc treeAnc het hj
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
    · exact Finset.mem_union_right _ h2

/-- Exact basis action of `eqBitsCircuit`: writes `decide (x ∘ a = x ∘ b)` into
`andTreeOut w hw eqAnc treeAnc`, preserving all wires outside `eqAnc ∪ treeAnc`. -/
theorem eval_eqBitsCircuit_ket {m w : ℕ} (hw : 1 ≤ w) (a b eqAnc : Fin w ↪ Fin m)
    (treeAnc : Fin (w - 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hae : Disjoint (Finset.univ.image a) (Finset.univ.image eqAnc))
    (hbe : Disjoint (Finset.univ.image b) (Finset.univ.image eqAnc))
    (het : Disjoint (Finset.univ.image eqAnc) (Finset.univ.image treeAnc))
    (x : Fin m → Bool)
    (hcleanE : ∀ i : Fin w, x (eqAnc i) = false)
    (hcleanT : ∀ i : Fin (w - 1), x (treeAnc i) = false) :
    ∃ y : Fin m → Bool,
      (eqBitsCircuit hw a b eqAnc treeAnc hab hae hbe het).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image eqAnc → j ∉ Finset.univ.image treeAnc → y j = x j) ∧
      y (andTreeOut w hw eqAnc treeAnc) = decide (x ∘ a = x ∘ b) := by
  set y₁ : Fin m → Bool := fun j ↦
    if h : ∃ i : Fin w, eqAnc i = j then (x (a h.choose) == x (b h.choose)) else x j
  have hlayer : ∀ hdisj, (LayeredCircuit.parList (List.ofFn fun i : Fin w ↦
      xnorBitGadget (a i) (b i) (eqAnc i)
        (ne_of_disjoint_image hae i i) (ne_of_disjoint_image hbe i i)) hdisj).eval (ket x) =
      ket y₁ := by
    intro hdisj
    rw [LayeredCircuit.eval_parList]
    have hseq : ∀ (l : List (Fin w)), l.Nodup → ∀ (z : Fin m → Bool),
        (∀ i ∈ l, z (eqAnc i) = false ∧ z (a i) = x (a i) ∧ z (b i) = x (b i)) →
        (LayeredCircuit.seqList (l.map fun i ↦
          xnorBitGadget (a i) (b i) (eqAnc i)
            (ne_of_disjoint_image hae i i) (ne_of_disjoint_image hbe i i))).eval (ket z) =
        ket (fun j ↦ if h : ∃ i ∈ l, eqAnc i = j then
          (x (a h.choose) == x (b h.choose)) else z j) := by
      intro l
      induction l with
      | nil => intro _ z _; simp
      | cons i l ih =>
        intro hnd z hz
        rw [List.nodup_cons] at hnd
        obtain ⟨he_i, ha_i, hb_i⟩ := hz i (List.mem_cons_self ..)
        simp only [List.map_cons, LayeredCircuit.seqList_cons, LayeredCircuit.eval_seq]
        rw [eval_xnorBitGadget_ket _ _ _ _ _ z he_i]
        set z' := Function.update z (eqAnc i) (z (a i) == z (b i))
        have hz' : ∀ k ∈ l, z' (eqAnc k) = false ∧ z' (a k) = x (a k) ∧ z' (b k) = x (b k) := by
          intro k hk
          have h1 : eqAnc k ≠ eqAnc i := fun h ↦ hnd.1 (eqAnc.injective h ▸ hk)
          have h2 : a k ≠ eqAnc i := ne_of_disjoint_image hae k i
          have h3 : b k ≠ eqAnc i := ne_of_disjoint_image hbe k i
          simpa [z', Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3] using hz k (List.mem_cons_of_mem _ hk)
        rw [ih hnd.2 z' hz']
        congr 1
        funext j
        by_cases hjl : ∃ k ∈ l, eqAnc k = j
        · have hcons : ∃ k ∈ i :: l, eqAnc k = j := by
            rcases hjl with ⟨k, hk, rfl⟩; exact ⟨k, List.mem_cons_of_mem _ hk, rfl⟩
          have hch : hcons.choose = hjl.choose :=
            eqAnc.injective (hcons.choose_spec.2.trans hjl.choose_spec.2.symm)
          simp only [hjl, hcons, ↓reduceDIte, hch]
        · by_cases hji : eqAnc i = j
          · have hcons : ∃ k ∈ i :: l, eqAnc k = j := ⟨i, List.mem_cons_self .., hji⟩
            have hch : hcons.choose = i := eqAnc.injective (hcons.choose_spec.2.trans hji.symm)
            subst j
            simp only [hjl, hcons, ↓reduceDIte, z', Function.update_self, ha_i, hb_i, hch]
          · have hcons : ¬∃ k ∈ i :: l, eqAnc k = j := by
              rintro ⟨k, hk, rfl⟩
              rcases List.mem_cons.mp hk with rfl | hk
              · exact hji rfl
              · exact hjl ⟨k, hk, rfl⟩
            simp only [hjl, hcons, ↓reduceDIte, z', Function.update_of_ne (Ne.symm hji)]
    have hmap : (List.ofFn fun i : Fin w ↦
        xnorBitGadget (a i) (b i) (eqAnc i)
          (ne_of_disjoint_image hae i i) (ne_of_disjoint_image hbe i i)) =
        (List.finRange w).map (fun i ↦
          xnorBitGadget (a i) (b i) (eqAnc i)
            (ne_of_disjoint_image hae i i) (ne_of_disjoint_image hbe i i)) := by
      rw [← List.ofFn_eq_map]
    rw [hmap, hseq (List.finRange w) (List.nodup_finRange w) x (fun i _ ↦ ⟨hcleanE i, rfl, rfl⟩)]
    congr 1
    funext j
    by_cases hj : ∃ i : Fin w, eqAnc i = j
    · have hj' : ∃ i ∈ List.finRange w, eqAnc i = j := by
        rcases hj with ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, rfl⟩
      have hch : hj'.choose = hj.choose :=
        eqAnc.injective (hj'.choose_spec.2.trans hj.choose_spec.symm)
      simp only [hj, hj', ↓reduceDIte, y₁, hch]
    · have hj' : ¬∃ i ∈ List.finRange w, eqAnc i = j := by
        rintro ⟨i, _, h⟩; exact hj ⟨i, h⟩
      simp only [hj, hj', ↓reduceDIte, y₁]
  have hy1_cleanT : ∀ i : Fin (w - 1), y₁ (treeAnc i) = false := fun i ↦ by
    have hnot : ¬∃ k : Fin w, eqAnc k = treeAnc i := by
      rintro ⟨k, hk⟩; exact ne_of_disjoint_image het k i hk
    simp [y₁, hnot, hcleanT i]
  obtain ⟨y₂, hy2_eval, hy2_off, hy2_out⟩ := eval_andTree_ket w hw eqAnc treeAnc het y₁ hy1_cleanT
  refine ⟨y₂, ?_, ?_, ?_⟩
  · simp only [eqBitsCircuit, LayeredCircuit.eval_seq, hlayer, hy2_eval]
  · intro j hje hjt
    rw [hy2_off j hjt]
    have hnot : ¬∃ k : Fin w, eqAnc k = j := by
      rintro ⟨k, rfl⟩; exact hje (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [y₁, hnot]
  · rw [hy2_out]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, funext_iff, Function.comp_apply]
    refine forall_congr' fun i ↦ ?_
    simp [y₁]

/-! ### Run-Length Monoid (`RunStats`) for `SFC` -/

/-- Run-length summary of a Boolean block for the balanced parallel prefix tree in `SFC`:
`all1` records whether every entry is `true`, `pref`/`suff` are the longest leading/trailing
`true`-runs, and `best` is the longest contiguous `true`-run inside the block. -/
@[ext] structure RunStats where
  /-- Whether every bit in the block is `true`. -/
  all1 : Bool
  /-- Length of the longest leading run of `true`s. -/
  pref : ℕ
  /-- Length of the longest trailing run of `true`s. -/
  suff : ℕ
  /-- Length of the longest contiguous run of `true`s anywhere in the block. -/
  best : ℕ
  deriving DecidableEq

namespace RunStats

/-- Leaf summary for a single Boolean bit. -/
@[expose] def leaf (b : Bool) : RunStats where
  all1 := b
  pref := b.toNat
  suff := b.toNat
  best := b.toNat

@[simp] theorem leaf_all1 (b : Bool) : (leaf b).all1 = b := rfl
@[simp] theorem leaf_pref (b : Bool) : (leaf b).pref = b.toNat := rfl
@[simp] theorem leaf_suff (b : Bool) : (leaf b).suff = b.toNat := rfl
@[simp] theorem leaf_best (b : Bool) : (leaf b).best = b.toNat := rfl

/-- Associative merge of adjacent left and right block summaries. -/
@[expose] def merge (L R : RunStats) : RunStats where
  all1 := L.all1 && R.all1
  pref := if L.all1 then L.pref + R.pref else L.pref
  suff := if R.all1 then L.suff + R.suff else R.suff
  best := max (max L.best R.best) (L.suff + R.pref)

@[simp] theorem merge_all1 (L R : RunStats) : (merge L R).all1 = (L.all1 && R.all1) := rfl

@[simp] theorem merge_pref (L R : RunStats) :
    (merge L R).pref = if L.all1 then L.pref + R.pref else L.pref := rfl

@[simp] theorem merge_suff (L R : RunStats) :
    (merge L R).suff = if R.all1 then L.suff + R.suff else R.suff := rfl

@[simp] theorem merge_best (L R : RunStats) :
    (merge L R).best = max (max L.best R.best) (L.suff + R.pref) := rfl

/-- Length of a contiguous `true`-run starting at offset `0` in `l`. -/
def leadingOnes : List Bool → ℕ
  | [] => 0
  | true :: t => leadingOnes t + 1
  | false :: _ => 0

/-- Length of a contiguous `true`-run ending at the end of `l`. -/
def trailingOnes (l : List Bool) : ℕ :=
  leadingOnes l.reverse

/-- Whether `l` contains a contiguous `true`-run of length `d`. -/
def HasTrueRun (l : List Bool) (d : ℕ) : Prop :=
  ∃ i : ℕ, i + d ≤ l.length ∧ ∀ t : ℕ, t < d → l[i + t]? = some true

/-- Recursive tree evaluation of `RunStats` on a power-of-two array `f : Fin (2 ^ h) → Bool`. -/
def evalPow : (h : ℕ) → (Fin (2 ^ h) → Bool) → RunStats
  | 0, f => leaf (f ⟨0, by simp⟩)
  | h + 1, f =>
    let fL : Fin (2 ^ h) → Bool := fun i ↦ f ⟨i.val, by rw [pow_succ]; omega⟩
    let fR : Fin (2 ^ h) → Bool := fun i ↦ f ⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩
    merge (evalPow h fL) (evalPow h fR)

theorem evalPow_zero (f : Fin (2 ^ 0) → Bool) :
    evalPow 0 f = leaf (f ⟨0, by simp⟩) := by
  rw [evalPow]

theorem evalPow_succ (h : ℕ) (f : Fin (2 ^ (h + 1)) → Bool) :
    evalPow (h + 1) f =
      merge (evalPow h fun i ↦ f ⟨i.val, by rw [pow_succ]; omega⟩)
        (evalPow h fun i ↦ f ⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩) := by
  rw [evalPow]

theorem evalPow_bounds (h : ℕ) (f : Fin (2 ^ h) → Bool) :
    (evalPow h f).pref ≤ 2 ^ h ∧ (evalPow h f).suff ≤ 2 ^ h ∧ (evalPow h f).best ≤ 2 ^ h := by
  induction h with
  | zero =>
    simp only [evalPow, leaf, pow_zero]
    cases f ⟨0, by simp⟩ <;> simp
  | succ h ih =>
    simp only [evalPow, merge]
    have hL := ih (fun i ↦ f ⟨i.val, by rw [pow_succ]; omega⟩)
    have hR := ih (fun i ↦ f ⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩)
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · omega

/-- Complete specification of `evalPow h f` in terms of `all1`, leading/trailing `true`-runs, and
the maximum contiguous `true`-run of `f`. -/
theorem evalPow_spec (h : ℕ) (f : Fin (2 ^ h) → Bool) :
    ((evalPow h f).all1 = true ↔ ∀ i : Fin (2 ^ h), f i = true) ∧
    (∀ d, d ≤ (evalPow h f).pref ↔
      ∃ _hd : d ≤ 2 ^ h, ∀ (i : ℕ) (_hi : i < d), f ⟨i, by omega⟩ = true) ∧
    (∀ d, d ≤ (evalPow h f).suff ↔
      ∃ _hd : d ≤ 2 ^ h, ∀ (i : ℕ) (_hi : i < d), f ⟨2 ^ h - 1 - i, by omega⟩ = true) ∧
    (∀ d, d ≤ (evalPow h f).best ↔
      ∃ a : ℕ, ∃ _ha : a + d ≤ 2 ^ h,
        ∀ (t : ℕ) (_ht : t < d), f ⟨a + t, by omega⟩ = true) := by
  induction h with
  | zero =>
    simp only [evalPow, leaf, pow_zero]
    cases hf : f ⟨0, by simp⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨⟨0, by simp⟩, by rw [hf]; exact Bool.false_ne_true⟩
      · intro d; simp only [Bool.toNat_false, Nat.le_zero]
        constructor
        · rintro rfl; exact ⟨Nat.zero_le 1, fun _ h ↦ by omega⟩
        · rintro ⟨hd, hall⟩
          by_contra hne
          have h0 := hall 0 (by omega)
          have hfin : (⟨0, by omega⟩ : Fin 1) = ⟨0, by simp⟩ := rfl
          rw [hfin, hf] at h0; exact Bool.false_ne_true h0
      · intro d; simp only [Bool.toNat_false, Nat.le_zero]
        constructor
        · rintro rfl; exact ⟨Nat.zero_le 1, fun _ h ↦ by omega⟩
        · rintro ⟨hd, hall⟩
          by_contra hne
          have h0 := hall 0 (by omega)
          have hfin : (⟨1 - 1 - 0, by omega⟩ : Fin 1) = ⟨0, by simp⟩ := rfl
          rw [hfin, hf] at h0; exact Bool.false_ne_true h0
      · intro d; simp only [Bool.toNat_false, Nat.le_zero]
        constructor
        · rintro rfl; exact ⟨0, by omega, fun _ h ↦ by omega⟩
        · rintro ⟨a, ha, hall⟩
          by_contra hne
          have h0 := hall 0 (by omega)
          have ha0 : a + 0 = 0 := by omega
          have hfin : (⟨a + 0, by omega⟩ : Fin 1) = ⟨0, by simp⟩ := Fin.ext ha0
          rw [hfin, hf] at h0; exact Bool.false_ne_true h0
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [true_iff]; intro i; have : i = ⟨0, by simp⟩ := Fin.ext (by omega); rwa [this]
      · intro d; simp only [Bool.toNat_true]
        constructor
        · intro hd; exact ⟨hd, fun i hi ↦ by
            have : (⟨i, by omega⟩ : Fin 1) = ⟨0, by simp⟩ := Fin.ext (by omega)
            rw [this, hf]⟩
        · exact fun ⟨hd, _⟩ ↦ hd
      · intro d; simp only [Bool.toNat_true]
        constructor
        · intro hd; exact ⟨hd, fun i hi ↦ by
            have : (⟨1 - 1 - i, by omega⟩ : Fin 1) = ⟨0, by simp⟩ := Fin.ext (by omega)
            rw [this, hf]⟩
        · exact fun ⟨hd, _⟩ ↦ hd
      · intro d; simp only [Bool.toNat_true]
        constructor
        · intro hd; exact ⟨0, by omega, fun t ht ↦ by
            have : (⟨0 + t, by omega⟩ : Fin 1) = ⟨0, by simp⟩ := Fin.ext (by omega)
            rw [this, hf]⟩
        · rintro ⟨a, ha, _⟩; omega
  | succ h ih =>
    set fL : Fin (2 ^ h) → Bool := fun i ↦ f ⟨i.val, by rw [pow_succ]; omega⟩
    set fR : Fin (2 ^ h) → Bool := fun i ↦ f ⟨2 ^ h + i.val, by rw [pow_succ]; omega⟩
    obtain ⟨hLa, hLp, hLs, hLb⟩ := ih fL
    obtain ⟨hRa, hRp, hRs, hRb⟩ := ih fR
    have hLbd := evalPow_bounds h fL
    have hRbd := evalPow_bounds h fR
    have hL_all_pref : (evalPow h fL).all1 = true → (evalPow h fL).pref = 2 ^ h := fun h1 ↦
      le_antisymm hLbd.1 ((hLp (2 ^ h)).mpr ⟨le_rfl, fun i hi ↦ hLa.mp h1 ⟨i, hi⟩⟩)
    have hR_all_suff : (evalPow h fR).all1 = true → (evalPow h fR).suff = 2 ^ h := fun h1 ↦
      le_antisymm hRbd.2.1
        ((hRs (2 ^ h)).mpr ⟨le_rfl, fun i hi ↦ hRa.mp h1 ⟨2 ^ h - 1 - i, by omega⟩⟩)
    have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
    have heval : evalPow (h + 1) f = merge (evalPow h fL) (evalPow h fR) := rfl
    rw [heval]
    simp only [merge]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Bool.and_eq_true, hLa, hRa]
      constructor
      · rintro ⟨hL, hR⟩ i
        by_cases hi : i.val < 2 ^ h
        · exact hL ⟨i.val, hi⟩
        · have := hR ⟨i.val - 2 ^ h, by omega⟩
          have hfin : (⟨2 ^ h + (i.val - 2 ^ h), by omega⟩ : Fin (2 ^ (h + 1))) = i :=
            Fin.ext (by dsimp; omega)
          simpa [fR, hfin] using this
      · intro hall; exact ⟨fun i ↦ hall _, fun i ↦ hall _⟩
    · intro d
      by_cases hL1 : (evalPow h fL).all1 = true
      · simp only [hL1, ↓reduceIte, hL_all_pref hL1]
        constructor
        · intro hd
          refine ⟨by omega, fun i hi ↦ ?_⟩
          by_cases hil : i < 2 ^ h
          · exact hLa.mp hL1 ⟨i, hil⟩
          · have hr : d - 2 ^ h ≤ (evalPow h fR).pref := by omega
            have hft := ((hRp (d - 2 ^ h)).mp hr).2 (i - 2 ^ h) (by omega)
            convert hft using 2
            exact Fin.ext (by dsimp; omega)
        · rintro ⟨hd, hall⟩
          by_cases hdl : d ≤ 2 ^ h
          · omega
          · have hr : d - 2 ^ h ≤ (evalPow h fR).pref := (hRp (d - 2 ^ h)).mpr
              ⟨by omega, fun i hi ↦ hall (2 ^ h + i) (by omega)⟩
            omega
      · simp only [Bool.eq_false_iff.mpr hL1, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hd
          have hres := (hLp d).mp hd
          exact ⟨by omega, fun i hi ↦ hres.2 i hi⟩
        · rintro ⟨hd, hall⟩
          have hlt : d < 2 ^ h := by
            by_contra hge
            apply hL1
            exact hLa.mpr fun i ↦ hall i.val (by omega)
          exact (hLp d).mpr ⟨by omega, fun i hi ↦ hall i hi⟩
    · intro d
      by_cases hR1 : (evalPow h fR).all1 = true
      · simp only [hR1, ↓reduceIte, hR_all_suff hR1]
        constructor
        · intro hd
          refine ⟨by omega, fun i hi ↦ ?_⟩
          by_cases hir : i < 2 ^ h
          · have hft := hRa.mp hR1 ⟨2 ^ h - 1 - i, by omega⟩
            convert hft using 2
            exact Fin.ext (by dsimp; omega)
          · have hl : d - 2 ^ h ≤ (evalPow h fL).suff := by omega
            have hft := ((hLs (d - 2 ^ h)).mp hl).2 (i - 2 ^ h) (by omega)
            convert hft using 2
            exact Fin.ext (by dsimp; omega)
        · rintro ⟨hd, hall⟩
          by_cases hdr : d ≤ 2 ^ h
          · omega
          · have hl : d - 2 ^ h ≤ (evalPow h fL).suff := (hLs (d - 2 ^ h)).mpr
              ⟨by omega, fun i hi ↦ by
                have hft := hall (2 ^ h + i) (by omega)
                convert hft using 2
                exact Fin.ext (by dsimp; omega)⟩
            omega
      · simp only [Bool.eq_false_iff.mpr hR1, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hd
          have hres := (hRs d).mp hd
          refine ⟨by omega, fun i hi ↦ ?_⟩
          have hft := hres.2 i hi
          convert hft using 2
          exact Fin.ext (by dsimp; omega)
        · rintro ⟨hd, hall⟩
          have hlt : d < 2 ^ h := by
            by_contra hge
            apply hR1
            refine hRa.mpr fun i ↦ ?_
            have hft := hall (2 ^ h - 1 - i.val) (by omega)
            convert hft using 2
            exact Fin.ext (by dsimp; omega)
          refine (hRs d).mpr ⟨by omega, fun i hi ↦ ?_⟩
          have hft := hall i hi
          convert hft using 2
          exact Fin.ext (by dsimp; omega)
    · intro d
      simp only [le_max_iff]
      constructor
      · rintro ((hL | hR) | hC)
        · obtain ⟨a, ha, hall⟩ := (hLb d).mp hL
          exact ⟨a, by omega, fun t ht ↦ hall t ht⟩
        · obtain ⟨a, ha, hall⟩ := (hRb d).mp hR
          refine ⟨2 ^ h + a, by omega, fun t ht ↦ ?_⟩
          have hft := hall t ht
          convert hft using 2
          exact Fin.ext (by dsimp; omega)
        · set s := min d (evalPow h fL).suff
          set p := d - s
          have hs : s ≤ (evalPow h fL).suff := min_le_right _ _
          have hp : p ≤ (evalPow h fR).pref := by omega
          have hLs_ok := (hLs s).mp hs
          have hRp_ok := (hRp p).mp hp
          refine ⟨2 ^ h - s, by omega, fun t ht ↦ ?_⟩
          by_cases hts : t < s
          · have hft := hLs_ok.2 (s - 1 - t) (by omega)
            convert hft using 2
            exact Fin.ext (by dsimp; omega)
          · have hft := hRp_ok.2 (t - s) (by omega)
            convert hft using 2
            exact Fin.ext (by dsimp; omega)
      · rintro ⟨a, ha, hall⟩
        by_cases hL : a + d ≤ 2 ^ h
        · left; left; exact (hLb d).mpr ⟨a, hL, fun t ht ↦ hall t ht⟩
        · by_cases hR : 2 ^ h ≤ a
          · left; right
            refine (hRb d).mpr ⟨a - 2 ^ h, by omega, fun t ht ↦ ?_⟩
            have := hall t ht
            have hfin : (⟨a + t, by omega⟩ : Fin (2 ^ (h + 1))) =
                ⟨2 ^ h + (a - 2 ^ h + t), by omega⟩ := Fin.ext (by dsimp; omega)
            simpa [fR, hfin] using this
          · right
            have hs : 2 ^ h - a ≤ (evalPow h fL).suff := (hLs (2 ^ h - a)).mpr
              ⟨by omega, fun i hi ↦ by
                have := hall (2 ^ h - a - 1 - i) (by omega)
                have hfin : (⟨a + (2 ^ h - a - 1 - i), by omega⟩ : Fin (2 ^ (h + 1))) =
                    ⟨2 ^ h - 1 - i, by omega⟩ := Fin.ext (by dsimp; omega)
                simpa [fL, hfin] using this⟩
            have hp : a + d - 2 ^ h ≤ (evalPow h fR).pref := (hRp (a + d - 2 ^ h)).mpr
              ⟨by omega, fun i hi ↦ by
                have := hall (2 ^ h - a + i) (by omega)
                have hfin : (⟨a + (2 ^ h - a + i), by omega⟩ : Fin (2 ^ (h + 1))) =
                    ⟨2 ^ h + i, by omega⟩ := Fin.ext (by dsimp; omega)
                simpa [fR, hfin] using this⟩
            omega

/-- **Circular run equivalence via array doubling**: for `n = 2^p` and `d ≤ n`, a circular
`true`-run of length `d` in `e : Fin n → Bool` exists iff `evalPow (p + 1)` on the doubled
array `k ↦ e (k % n)` has `best ≥ d`. -/
theorem circ_run_iff_doubled_best_ge {p : ℕ} (e : Fin (2 ^ p) → Bool) {d : ℕ} (hd : d ≤ 2 ^ p) :
    (∃ i : Fin (2 ^ p), ∀ t : ℕ, t < d →
      e ⟨(i.val + t) % 2 ^ p, Nat.mod_lt _ (by positivity)⟩ = true) ↔
      d ≤ (evalPow (p + 1) (fun k : Fin (2 ^ (p + 1)) ↦
        e ⟨k.val % 2 ^ p, Nat.mod_lt _ (by positivity)⟩)).best := by
  rw [(evalPow_spec (p + 1) (fun k : Fin (2 ^ (p + 1)) ↦
    e ⟨k.val % 2 ^ p, Nat.mod_lt _ (by positivity)⟩)).2.2.2 d]
  have h2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ]; omega
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, by omega, fun t ht ↦ hi t ht⟩
  · rintro ⟨a, _, ha⟩
    refine ⟨⟨a % 2 ^ p, Nat.mod_lt _ (by positivity)⟩, fun t ht ↦ ?_⟩
    have := ha t ht
    have hmod : (a % 2 ^ p + t) % 2 ^ p = (a + t) % 2 ^ p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [hmod] using this

end RunStats

end

end Papers.arxiv_2309_01250
