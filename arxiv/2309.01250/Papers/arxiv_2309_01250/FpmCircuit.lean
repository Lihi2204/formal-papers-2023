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

public import Papers.arxiv_2309_01250.RotCircuit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fixed Prefix Matching Circuit (`FPM`)

This module constructs the explicit elementary-gate quantum circuit `fpmCircuit` for the
fixed-prefix matching operator `FPM` (`arXiv:2309.01250`, Section 4, `main.tex:396-404`, Table 2):
checking `phiPred x y 0 0 d` for strings of length `2^p` over `w`-bit characters and a
`(p+1)`-bit length `d ≤ 2^p`, with Bennett uncomputation restoring all clean ancillas in depth
`≤ 10 * p + 2 ⌈log₂ w⌉ + 23 = O(log n + log w)`.
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum

public section

/-! ### Fixed Prefix Matching `FPM` (`main.tex:396-404`, Table 2) -/

/-- Implication gadget (`ok := !(lt && !eq)`, restoring `lt` and `eq`, `depth = 4`). -/
private noncomputable def impBitGadget {m : ℕ} (lt eq ok : Fin m)
    (hle : lt ≠ eq) (hlo : lt ≠ ok) (heo : eq ≠ ok) : LayeredCircuit m :=
  LayeredCircuit.seq (xGate eq)
    (LayeredCircuit.seq (toffoliGate lt eq ok hle hlo heo)
      (LayeredCircuit.seq (xGate eq) (xGate ok)))

private theorem depth_impBitGadget {m : ℕ} (lt eq ok : Fin m)
    (hle : lt ≠ eq) (hlo : lt ≠ ok) (heo : eq ≠ ok) :
    (impBitGadget lt eq ok hle hlo heo).depth = 4 := by
  simp [impBitGadget]

private theorem wireSet_impBitGadget {m : ℕ} (lt eq ok : Fin m)
    (hle : lt ≠ eq) (hlo : lt ≠ ok) (heo : eq ≠ ok) :
    (impBitGadget lt eq ok hle hlo heo).wireSet = {lt, eq, ok} := by
  ext j
  simp only [impBitGadget, LayeredCircuit.wireSet_seq, wireSet_xGate, wireSet_toffoliGate,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem eval_impBitGadget_ket {m : ℕ} (lt eq ok : Fin m)
    (hle : lt ≠ eq) (hlo : lt ≠ ok) (heo : eq ≠ ok)
    (x : Fin m → Bool) (hok : x ok = false) :
    (impBitGadget lt eq ok hle hlo heo).eval (ket x) =
      ket (Function.update x ok (!(x lt && !x eq))) := by
  simp only [impBitGadget, LayeredCircuit.eval_seq, eval_xGate_ket, eval_toffoliGate_ket]
  congr 1
  funext j
  by_cases hjo : j = ok
  · subst j
    simp only [Function.update_self, Function.update_of_ne heo, Function.update_of_ne heo.symm,
      Function.update_of_ne hle, hok]
    cases x lt <;> cases x eq <;> rfl
  · by_cases hje : j = eq
    · subst j
      simp [Function.update_of_ne heo]
    · simp [Function.update_of_ne hjo, Function.update_of_ne hje]

/-- Scratch wires needed per character position `k ∈ Fin (2^p)` in `fpmCircuit`. -/
@[expose] def fpmRowSize (p w : ℕ) : ℕ :=
  w + (w - 1) + (p + 2)

/-- Total clean ancillas required by `fpmCircuit` for strings of length `2^p` over `w`-bit chars. -/
@[expose] def fpmAncSize (p w : ℕ) : ℕ :=
  (p + 1) * 2 ^ p + 2 ^ p * fpmRowSize p w + 2 ^ p + (2 ^ p - 1)

/-- Forward (uncomputed) body of `FPM`: writes `phiPred x y 0 0 d` into `andTreeOut` of `okPool`. -/
private noncomputable def fpmCompute {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (anc : Fin (fpmAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc)) :
    LayeredCircuit m :=
  let o1 := (p + 1) * 2 ^ p
  let o2 := o1 + 2 ^ p * fpmRowSize p w
  let o3 := o2 + 2 ^ p
  let dCopy : Fin ((p + 1) * 2 ^ p) ↪ Fin m :=
    embSlice (B := (p + 1) * 2 ^ p) anc 0 (by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize]; omega)
  let rowPool : Fin (2 ^ p * fpmRowSize p w) ↪ Fin m :=
    embSlice (B := 2 ^ p * fpmRowSize p w) anc o1 (by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize, o1]; omega)
  let okPool : Fin (2 ^ p) ↪ Fin m :=
    embSlice (B := 2 ^ p) anc o2 (by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize, o1, o2]; omega)
  let treeAnc : Fin (2 ^ p - 1) ↪ Fin m :=
    embSlice (B := 2 ^ p - 1) anc o3 (by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize, o1, o2, o3]; omega)
  have hd_dc : Disjoint (Finset.univ.image dReg) (Finset.univ.image dCopy) :=
    Disjoint.mono_right (image_embSlice_subset anc _ _) hda
  let hfanList : List (LayeredCircuit m) := List.ofFn fun b : Fin (p + 1) ↦
    have hb : dReg b ∉ Finset.univ.image (embRow dCopy b) := fun hm ↦
      Finset.disjoint_left.mp hd_dc (Finset.mem_image_of_mem _ (Finset.mem_univ b))
        (image_embRow_subset dCopy b hm)
    fanoutTree (2 ^ p + 1) (embCons (dReg b) (embRow dCopy b) hb)
  have hfanDisj : hfanList.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.wireSet c₂.wireSet) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [hfanList, List.getElem_ofFn]
    have hne : (⟨i, by simpa [hfanList] using hi⟩ : Fin (p + 1)) ≠
        ⟨j, by simpa [hfanList] using hj⟩ := fun h ↦ by have := Fin.mk.inj h; omega
    refine Disjoint.mono (wireSet_fanoutTree_subset _ _) (wireSet_fanoutTree_subset _ _) ?_
    rw [image_embCons, image_embCons]
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [Finset.mem_insert] at hz₁ hz₂
    rcases hz₁ with rfl | hz₁ <;> rcases hz₂ with h | hz₂
    · exact hne (dReg.injective h)
    · exact Finset.disjoint_left.mp hd_dc (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (image_embRow_subset dCopy _ hz₂)
    · exact Finset.disjoint_left.mp hd_dc
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
        (image_embRow_subset dCopy _ hz₁)
    · exact Finset.disjoint_left.mp (disjoint_embRow dCopy hne) hz₁ hz₂
  let stage1 := LayeredCircuit.parList hfanList hfanDisj
  let hrowCirc : Fin (2 ^ p) → LayeredCircuit m := fun k ↦
    let r := embRow rowPool k
    let eqAnc : Fin w ↪ Fin m := embSlice r 0 (by dsimp only [fpmRowSize]; omega)
    let eqTree : Fin (w - 1) ↪ Fin m := embSlice r w (by dsimp only [fpmRowSize]; omega)
    let ltCar : Fin (p + 2) ↪ Fin m := embSlice r (w + (w - 1)) (by dsimp only [fpmRowSize]; omega)
    have hab : Disjoint (Finset.univ.image (embRow xStr k)) (Finset.univ.image (embRow yStr k)) :=
      Disjoint.mono (image_embRow_subset xStr k) (image_embRow_subset yStr k) hxy
    have hae : Disjoint (Finset.univ.image (embRow xStr k)) (Finset.univ.image eqAnc) :=
      Disjoint.mono (image_embRow_subset xStr k)
        ((image_embSlice_subset r _ _).trans
          ((image_embRow_subset rowPool k).trans (image_embSlice_subset anc _ _))) hxa
    have hbe : Disjoint (Finset.univ.image (embRow yStr k)) (Finset.univ.image eqAnc) :=
      Disjoint.mono (image_embRow_subset yStr k)
        ((image_embSlice_subset r _ _).trans
          ((image_embRow_subset rowPool k).trans (image_embSlice_subset anc _ _))) hya
    have het : Disjoint (Finset.univ.image eqAnc) (Finset.univ.image eqTree) :=
      disjoint_embSlice r (off₁ := 0) (B₁ := w) (off₂ := w) (B₂ := w - 1) _ _ (by omega)
    have hdc : Disjoint (Finset.univ.image (embCol dCopy k)) (Finset.univ.image ltCar) :=
      Disjoint.mono (image_embCol_subset dCopy k)
        ((image_embSlice_subset r _ _).trans (image_embRow_subset rowPool k))
        (disjoint_embSlice anc _ _ (by simp [o1]))
    let cEq := eqBitsCircuit hw (embRow xStr k) (embRow yStr k) eqAnc eqTree hab hae hbe het
    let cLt := ltConstCircuit k.val (embCol dCopy k) ltCar hdc
    let eqOut := andTreeOut w hw eqAnc eqTree
    let ltOut := ltCar ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
    have hle : ltOut ≠ eqOut := by
      intro hEq
      have hm : eqOut ∈ Finset.univ.image eqAnc ∪ Finset.univ.image eqTree :=
        mem_andTreeOut w hw eqAnc eqTree
      rw [← hEq, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact Finset.disjoint_left.mp (disjoint_embSlice r (off₁ := 0) (B₁ := w)
          (off₂ := w + (w - 1)) (B₂ := p + 2) _ _ (by omega)) h1
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.disjoint_left.mp (disjoint_embSlice r (off₁ := w) (B₁ := w - 1)
          (off₂ := w + (w - 1)) (B₂ := p + 2) _ _ (by omega)) h2
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hr_ok : Disjoint (Finset.univ.image r) (Finset.univ.image okPool) :=
      Disjoint.mono_left (image_embRow_subset rowPool k)
        (disjoint_embSlice anc _ _ (by simp [o2]))
    have hlo : ltOut ≠ okPool k :=
      ne_of_disjoint_image (Disjoint.mono_left (image_embSlice_subset r _ _) hr_ok) _ k
    have heo : eqOut ≠ okPool k := by
      intro hEq
      have hm : eqOut ∈ Finset.univ.image r := by
        rcases Finset.mem_union.mp (mem_andTreeOut w hw eqAnc eqTree) with h1 | h2
        · exact image_embSlice_subset r _ _ h1
        · exact image_embSlice_subset r _ _ h2
      exact Finset.disjoint_left.mp hr_ok hm (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    LayeredCircuit.seq cEq
      (LayeredCircuit.seq cLt (impBitGadget ltOut eqOut (okPool k) hle hlo heo))
  have hrowWs : ∀ k : Fin (2 ^ p), (hrowCirc k).wireSet ⊆
      Finset.univ.image (embRow xStr k) ∪ Finset.univ.image (embRow yStr k) ∪
      Finset.univ.image (embCol dCopy k) ∪ Finset.univ.image (embRow rowPool k) ∪ {okPool k} := by
    intro k z hz
    simp only [hrowCirc, LayeredCircuit.wireSet_seq, Finset.mem_union] at hz
    rcases hz with h1 | (h2 | h3)
    · have hm := wireSet_eqBitsCircuit_subset hw _ _ _ _ _ _ _ _ h1
      simp only [Finset.mem_union] at hm
      rcases hm with ((h | h) | h) | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ h)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ h)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
    · have hm := wireSet_ltConstCircuit_subset k.val _ _ _ h2
      rcases Finset.mem_union.mp hm with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
    · rw [wireSet_impBitGadget] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (image_embSlice_subset _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hrowDisj : (List.ofFn hrowCirc).Pairwise (fun c₁ c₂ ↦ Disjoint c₁.wireSet c₂.wireSet) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    set k₁ : Fin (2 ^ p) := ⟨i, by simpa using hi⟩
    set k₂ : Fin (2 ^ p) := ⟨j, by simpa using hj⟩
    have hne : k₁ ≠ k₂ := fun h ↦ by have := Fin.mk.inj h; omega
    refine Disjoint.mono (hrowWs k₁) (hrowWs k₂) ?_
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton] at hz₁ hz₂
    have hS1 : Finset.univ.image (embCol dCopy k₁) ⊆ Finset.univ.image dCopy :=
      image_embCol_subset dCopy k₁
    have hS2 : Finset.univ.image (embCol dCopy k₂) ⊆ Finset.univ.image dCopy :=
      image_embCol_subset dCopy k₂
    have hR1 : Finset.univ.image (embRow rowPool k₁) ⊆ Finset.univ.image rowPool :=
      image_embRow_subset rowPool k₁
    have hR2 : Finset.univ.image (embRow rowPool k₂) ⊆ Finset.univ.image rowPool :=
      image_embRow_subset rowPool k₂
    have hdc_r : Disjoint (Finset.univ.image dCopy) (Finset.univ.image rowPool) :=
      disjoint_embSlice anc _ _ (by simp [o1])
    have hdc_o : Disjoint (Finset.univ.image dCopy) (Finset.univ.image okPool) :=
      disjoint_embSlice anc _ _ (by simp [o1, o2])
    have hr_o : Disjoint (Finset.univ.image rowPool) (Finset.univ.image okPool) :=
      disjoint_embSlice anc _ _ (by simp [o2])
    have hda_sub : ∀ s : Finset (Fin m), s ⊆ Finset.univ.image anc →
        Disjoint (Finset.univ.image (embRow xStr k₁)) s ∧
        Disjoint (Finset.univ.image (embRow yStr k₁)) s ∧
        Disjoint (Finset.univ.image (embRow xStr k₂)) s ∧
        Disjoint (Finset.univ.image (embRow yStr k₂)) s := fun s hs ↦
      ⟨Disjoint.mono (image_embRow_subset xStr k₁) hs hxa,
       Disjoint.mono (image_embRow_subset yStr k₁) hs hya,
       Disjoint.mono (image_embRow_subset xStr k₂) hs hxa,
       Disjoint.mono (image_embRow_subset yStr k₂) hs hya⟩
    rcases hz₁ with (((h1 | h1) | h1) | h1) | rfl <;>
    rcases hz₂ with (((h2 | h2) | h2) | h2) | h2
    · exact Finset.disjoint_left.mp (disjoint_embRow xStr hne) h1 h2
    · exact Finset.disjoint_left.mp (Disjoint.mono (image_embRow_subset xStr k₁)
        (image_embRow_subset yStr k₂) hxy) h1 h2
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).1 h1 (hS2 h2)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).1 h1 (hR2 h2)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).1 h1
        (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h2.symm⟩)
    · exact Finset.disjoint_left.mp (Disjoint.mono (image_embRow_subset xStr k₂)
        (image_embRow_subset yStr k₁) hxy) h2 h1
    · exact Finset.disjoint_left.mp (disjoint_embRow yStr hne) h1 h2
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.1 h1 (hS2 h2)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.1 h1 (hR2 h2)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.1 h1
        (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h2.symm⟩)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.1 h2 (hS1 h1)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.2 h2 (hS1 h1)
    · exact Finset.disjoint_left.mp (disjoint_embCol dCopy hne) h1 h2
    · exact Finset.disjoint_left.mp hdc_r (hS1 h1) (hR2 h2)
    · exact Finset.disjoint_left.mp hdc_o (hS1 h1)
        (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h2.symm⟩)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.1 h2 (hR1 h1)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.2 h2 (hR1 h1)
    · exact Finset.disjoint_left.mp hdc_r (hS2 h2) (hR1 h1)
    · exact Finset.disjoint_left.mp (disjoint_embRow rowPool hne) h1 h2
    · exact Finset.disjoint_left.mp hr_o (hR1 h1)
        (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h2.symm⟩)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.1 h2
        (Finset.mem_image_of_mem _ (Finset.mem_univ k₁))
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.2 h2
        (Finset.mem_image_of_mem _ (Finset.mem_univ k₁))
    · exact Finset.disjoint_left.mp hdc_o (hS2 h2) (Finset.mem_image_of_mem _ (Finset.mem_univ k₁))
    · exact Finset.disjoint_left.mp hr_o (hR2 h2) (Finset.mem_image_of_mem _ (Finset.mem_univ k₁))
    · exact hne (okPool.injective h2)
  let stage2 := LayeredCircuit.parList (List.ofFn hrowCirc) hrowDisj
  have hok_tr : Disjoint (Finset.univ.image okPool) (Finset.univ.image treeAnc) :=
    disjoint_embSlice anc _ _ (by simp [o2, o3])
  let stage3 := andTree (2 ^ p) (Nat.one_le_two_pow) okPool treeAnc hok_tr
  let _ := hxd; let _ := hyd
  LayeredCircuit.seq stage1 (LayeredCircuit.seq stage2 stage3)

/-- Output wire inside `anc` holding `phiPred x y 0 0 d` after `fpmCompute`. -/
private def fpmOutWire {m p w : ℕ} (anc : Fin (fpmAncSize p w) ↪ Fin m) : Fin m :=
  let o1 := (p + 1) * 2 ^ p
  let o2 := o1 + 2 ^ p * fpmRowSize p w
  let o3 := o2 + 2 ^ p
  let okPool : Fin (2 ^ p) ↪ Fin m :=
    embSlice anc o2 (by dsimp only [fpmAncSize, o1, o2]; omega)
  let treeAnc : Fin (2 ^ p - 1) ↪ Fin m :=
    embSlice anc o3 (by dsimp only [fpmAncSize, o1, o2, o3]; omega)
  andTreeOut (2 ^ p) Nat.one_le_two_pow okPool treeAnc

private theorem mem_fpmOutWire {m p w : ℕ} (anc : Fin (fpmAncSize p w) ↪ Fin m) :
    fpmOutWire anc ∈ Finset.univ.image anc := by
  unfold fpmOutWire
  rcases Finset.mem_union.mp (mem_andTreeOut (2 ^ p) Nat.one_le_two_pow _ _) with h | h
  · exact image_embSlice_subset anc _ _ h
  · exact image_embSlice_subset anc _ _ h

private theorem depth_fpmCompute_le {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (anc : Fin (fpmAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc)) :
    (fpmCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda).depth ≤
      5 * p + Nat.clog 2 w + 11 := by
  simp only [fpmCompute, LayeredCircuit.depth_seq]
  have h1 : Nat.clog 2 (2 ^ p + 1) ≤ p + 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega)]
    have h2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ]; omega
    have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  calc _ ≤ (p + 1) + ((Nat.clog 2 w + 3 * (p + 1) + 7) + p) :=
        Nat.add_le_add
          (LayeredCircuit.depth_parList_le _ _ (d := p + 1) fun C hC ↦ by
            rcases List.mem_ofFn.mp hC with ⟨b, rfl⟩
            exact le_trans (depth_fanoutTree_le _ _) h1)
          (Nat.add_le_add
            (LayeredCircuit.depth_parList_le _ _ (d := Nat.clog 2 w + 3 * (p + 1) + 7) fun C hC ↦ by
              rcases List.mem_ofFn.mp hC with ⟨k, rfl⟩
              simp only [LayeredCircuit.depth_seq, depth_impBitGadget]
              calc _ ≤ (Nat.clog 2 w + 3) + (3 * (p + 1) + 4) :=
                    Nat.add_le_add (depth_eqBitsCircuit_le hw ..)
                      (Nat.add_le_add (depth_ltConstCircuit_le k.val ..) le_rfl)
                _ = Nat.clog 2 w + 3 * (p + 1) + 7 := by omega)
            (le_trans (depth_andTree_le ..) (by simp [Nat.clog_pow])))
    _ ≤ 5 * p + Nat.clog 2 w + 11 := by omega

private theorem wireSet_fpmCompute_subset {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (anc : Fin (fpmAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc)) :
    (fpmCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda).wireSet ⊆
      Finset.univ.image xStr ∪ Finset.univ.image yStr ∪
        Finset.univ.image dReg ∪ Finset.univ.image anc := by
  intro j hj
  simp only [fpmCompute, LayeredCircuit.wireSet_seq, LayeredCircuit.mem_wireSet_parList,
    Finset.mem_union] at hj
  rcases hj with ⟨C, hC, hjC⟩ | (⟨C, hC, hjC⟩ | hj3)
  · rcases List.mem_ofFn.mp hC with ⟨b, rfl⟩
    have hm := wireSet_fanoutTree_subset _ _ hjC
    rw [image_embCons, Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
    · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _ (image_embRow_subset _ b hm))
  · rcases List.mem_ofFn.mp hC with ⟨k, rfl⟩
    simp only [LayeredCircuit.wireSet_seq, Finset.mem_union] at hjC
    rcases hjC with h1 | (h2 | h3)
    · have hm := wireSet_eqBitsCircuit_subset hw _ _ _ _ _ _ _ _ h1
      simp only [Finset.mem_union] at hm
      rcases hm with ((h | h) | h) | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (image_embRow_subset xStr k h)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (image_embRow_subset yStr k h)))
      · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
          (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
      · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
          (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
    · have hm := wireSet_ltConstCircuit_subset k.val _ _ _ h2
      rcases Finset.mem_union.mp hm with h | h
      · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _ (image_embCol_subset _ k h))
      · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
          (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
    · rw [wireSet_impBitGadget] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
          (image_embRow_subset _ k (image_embSlice_subset _ _ _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
      · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
        · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
            (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
        · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
            (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
      · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  · have hm := wireSet_andTree_subset (2 ^ p) Nat.one_le_two_pow _ _ _ hj3
    rcases Finset.mem_union.mp hm with h | h
    · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _ h)
    · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _ h)

private theorem eval_fpmCompute_ket {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (anc : Fin (fpmAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (fpmAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    ∃ y : Fin m → Bool,
      (fpmCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image anc → y j = x j) ∧
      y (fpmOutWire anc) =
        phiPred (readStr x xStr) (readStr x yStr) 0 0 (decodeBits (x ∘ dReg)) := by
  let o1 := (p + 1) * 2 ^ p
  let o2 := o1 + 2 ^ p * fpmRowSize p w
  let o3 := o2 + 2 ^ p
  let dCopy : Fin ((p + 1) * 2 ^ p) ↪ Fin m :=
    embSlice (B := (p + 1) * 2 ^ p) anc 0 (by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize]; omega)
  let rowPool : Fin (2 ^ p * fpmRowSize p w) ↪ Fin m :=
    embSlice (B := 2 ^ p * fpmRowSize p w) anc o1 (by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize, o1]; omega)
  let okPool : Fin (2 ^ p) ↪ Fin m :=
    embSlice (B := 2 ^ p) anc o2 (by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize, o1, o2]; omega)
  let treeAnc : Fin (2 ^ p - 1) ↪ Fin m :=
    embSlice (B := 2 ^ p - 1) anc o3 (by
      have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize, o1, o2, o3]; omega)
  have hd_dc : Disjoint (Finset.univ.image dReg) (Finset.univ.image dCopy) :=
    Disjoint.mono_right (image_embSlice_subset anc _ _) hda
  let cs1 : Fin (p + 1) → LayeredCircuit m := fun b ↦
    have hb : dReg b ∉ Finset.univ.image (embRow dCopy b) := fun hm ↦
      Finset.disjoint_left.mp hd_dc (Finset.mem_image_of_mem _ (Finset.mem_univ b))
        (image_embRow_subset dCopy b hm)
    fanoutTree (2 ^ p + 1) (embCons (dReg b) (embRow dCopy b) hb)
  let W1 : Fin (p + 1) → Finset (Fin m) :=
    fun b ↦ insert (dReg b) (Finset.univ.image (embRow dCopy b))
  have hW1_disj : ∀ a b, a ≠ b → Disjoint (W1 a) (W1 b) := fun a b hne ↦ by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [W1, Finset.mem_insert] at hz₁ hz₂
    rcases hz₁ with rfl | hz₁ <;> rcases hz₂ with h | hz₂
    · exact hne (dReg.injective h)
    · exact Finset.disjoint_left.mp hd_dc (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (image_embRow_subset dCopy b hz₂)
    · exact Finset.disjoint_left.mp hd_dc
        (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h.symm⟩)
        (image_embRow_subset dCopy a hz₁)
    · exact Finset.disjoint_left.mp (disjoint_embRow dCopy hne) hz₁ hz₂
  have hs1_eval : ∀ b : Fin (p + 1), ∃ y_b : Fin m → Bool,
      (cs1 b).eval (ket x) = ket y_b ∧ (∀ j, j ∉ W1 b → y_b j = x j) := fun b ↦ by
    have hb : dReg b ∉ Finset.univ.image (embRow dCopy b) := fun hm ↦
      Finset.disjoint_left.mp hd_dc (Finset.mem_image_of_mem _ (Finset.mem_univ b))
        (image_embRow_subset dCopy b hm)
    let ws := embCons (dReg b) (embRow dCopy b) hb
    have hcl : ∀ i : Fin (2 ^ p + 1), i.val ≠ 0 → x (ws i) = false := fun i hi ↦ by
      have : ws i = embRow dCopy b ⟨i.val - 1, by omega⟩ := by simp [ws, embCons_apply, hi]
      rw [this]; exact hclean _
    refine ⟨fun j ↦ if ∃ i, ws i = j then x (dReg b) else x j, ?_, ?_⟩
    · have h := eval_fanoutTree_ket (2 ^ p + 1) (Nat.succ_pos _) ws x hcl
      rwa [show ws ⟨0, Nat.succ_pos _⟩ = dReg b from embCons_zero _ _ hb] at h
    · intro j hj
      have hnot : ¬∃ i, ws i = j := by
        rintro ⟨i, hi⟩
        have hm : j ∈ Finset.univ.image ws := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        rw [image_embCons] at hm; exact hj hm
      simp [hnot]
  have hs1_all : ∀ hdisj, ∃ y₁ : Fin m → Bool,
      (LayeredCircuit.parList (List.ofFn cs1) hdisj).eval (ket x) = ket y₁ ∧
      (∀ j, j ∉ Finset.univ.image dCopy → y₁ j = x j) ∧
      (∀ (b : Fin (p + 1)) (k : Fin (2 ^ p)), y₁ (embRow dCopy b k) = x (dReg b)) := by
    intro hdisj
    obtain ⟨y₁, hy1_eval, hy1_off, hy1_in⟩ := eval_parList_disjoint_ket cs1 hdisj W1
      (fun b ↦ by
        dsimp only [cs1, W1]
        rw [← image_embCons]
        exact wireSet_fanoutTree_subset _ _) hW1_disj x hs1_eval
    refine ⟨y₁, hy1_eval, ?_, ?_⟩
    · intro j hj
      by_cases hjd : j ∈ Finset.univ.image dReg
      · rcases Finset.mem_image.mp hjd with ⟨b, _, rfl⟩
        obtain ⟨yb, hyb_eval, hyb_eq⟩ := hy1_in b (dReg b) (Finset.mem_insert_self _ _)
        obtain ⟨yb', hyb'_eval, _⟩ := hs1_eval b
        have hb : dReg b ∉ Finset.univ.image (embRow dCopy b) := fun hm ↦
          Finset.disjoint_left.mp hd_dc (Finset.mem_image_of_mem _ (Finset.mem_univ b))
            (image_embRow_subset dCopy b hm)
        let ws := embCons (dReg b) (embRow dCopy b) hb
        have hcl : ∀ i : Fin (2 ^ p + 1), i.val ≠ 0 → x (ws i) = false := fun i hi ↦ by
          have : ws i = embRow dCopy b ⟨i.val - 1, by omega⟩ := by simp [ws, embCons_apply, hi]
          rw [this]; exact hclean _
        have hfan := eval_fanoutTree_ket (2 ^ p + 1) (Nat.succ_pos _) ws x hcl
        rw [show ws ⟨0, Nat.succ_pos _⟩ = dReg b from embCons_zero _ _ hb] at hfan
        have hkeq : ket yb = ket (fun j ↦ if ∃ i, ws i = j then x (dReg b) else x j) :=
          hyb_eval.symm.trans hfan
        have hyb_val := congrFun (ket_injective hkeq) (dReg b)
        rw [hyb_eq, hyb_val]
        simp [show ∃ i, ws i = dReg b from ⟨⟨0, Nat.succ_pos _⟩, embCons_zero _ _ hb⟩]
      · refine hy1_off j fun b hjb ↦ ?_
        rcases Finset.mem_insert.mp hjb with rfl | hjb
        · exact hjd (Finset.mem_image_of_mem _ (Finset.mem_univ b))
        · exact hj (image_embRow_subset dCopy b hjb)
    · intro b k
      obtain ⟨yb, hyb_eval, hyb_eq⟩ := hy1_in b (embRow dCopy b k)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      have hb : dReg b ∉ Finset.univ.image (embRow dCopy b) := fun hm ↦
        Finset.disjoint_left.mp hd_dc (Finset.mem_image_of_mem _ (Finset.mem_univ b))
          (image_embRow_subset dCopy b hm)
      let ws := embCons (dReg b) (embRow dCopy b) hb
      have hcl : ∀ i : Fin (2 ^ p + 1), i.val ≠ 0 → x (ws i) = false := fun i hi ↦ by
        have : ws i = embRow dCopy b ⟨i.val - 1, by omega⟩ := by simp [ws, embCons_apply, hi]
        rw [this]; exact hclean _
      have hfan := eval_fanoutTree_ket (2 ^ p + 1) (Nat.succ_pos _) ws x hcl
      rw [show ws ⟨0, Nat.succ_pos _⟩ = dReg b from embCons_zero _ _ hb] at hfan
      have hkeq : ket yb = ket (fun j ↦ if ∃ i, ws i = j then x (dReg b) else x j) :=
        hyb_eval.symm.trans hfan
      have hyb_val := congrFun (ket_injective hkeq) (embRow dCopy b k)
      rw [hyb_eq, hyb_val]
      simp [show ∃ i, ws i = embRow dCopy b k from ⟨k.succ, embCons_succ _ _ hb k⟩]
  -- Now evaluate the full 3-stage `fpmCompute`!
  unfold fpmCompute
  simp only [LayeredCircuit.eval_seq]
  obtain ⟨y₁, hy1_eval, hy1_off, hy1_dc⟩ := hs1_all _
  rw [hy1_eval]
  -- Stage 2: evaluate per-position circuits in parallel
  have hy1_not_dc : ∀ (B off : ℕ) (h : off + B ≤ fpmAncSize p w),
      o1 ≤ off → ∀ i : Fin B, y₁ (embSlice anc off h i) = false := fun B off h hoff i ↦ by
    rw [hy1_off _ fun hm ↦ Finset.disjoint_left.mp
      (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := off) (B₂ := B) _ h (by omega))
      hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)), embSlice_apply, hclean _]
  have hy1_x : ∀ (k : Fin (2 ^ p)) (c : Fin w), y₁ (embRow xStr k c) = x (embRow xStr k c) :=
    fun k c ↦ hy1_off _ fun hm ↦ Finset.disjoint_left.mp hxa
      (image_embRow_subset xStr k (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
      (image_embSlice_subset anc _ _ hm)
  have hy1_y : ∀ (k : Fin (2 ^ p)) (c : Fin w), y₁ (embRow yStr k c) = x (embRow yStr k c) :=
    fun k c ↦ hy1_off _ fun hm ↦ Finset.disjoint_left.mp hya
      (image_embRow_subset yStr k (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
      (image_embSlice_subset anc _ _ hm)
  let W2 : Fin (2 ^ p) → Finset (Fin m) := fun k ↦
    Finset.univ.image (embRow xStr k) ∪ Finset.univ.image (embRow yStr k) ∪
    Finset.univ.image (embCol dCopy k) ∪ Finset.univ.image (embRow rowPool k) ∪ {okPool k}
  have hW2_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (W2 k₁) (W2 k₂) := fun k₁ k₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [W2, Finset.mem_union, Finset.mem_singleton] at hz₁ hz₂
    have hS1 : Finset.univ.image (embCol dCopy k₁) ⊆ Finset.univ.image dCopy :=
      image_embCol_subset dCopy k₁
    have hS2 : Finset.univ.image (embCol dCopy k₂) ⊆ Finset.univ.image dCopy :=
      image_embCol_subset dCopy k₂
    have hR1 : Finset.univ.image (embRow rowPool k₁) ⊆ Finset.univ.image rowPool :=
      image_embRow_subset rowPool k₁
    have hR2 : Finset.univ.image (embRow rowPool k₂) ⊆ Finset.univ.image rowPool :=
      image_embRow_subset rowPool k₂
    have hdc_r : Disjoint (Finset.univ.image dCopy) (Finset.univ.image rowPool) :=
      disjoint_embSlice anc _ _ (by simp [o1])
    have hdc_o : Disjoint (Finset.univ.image dCopy) (Finset.univ.image okPool) :=
      disjoint_embSlice anc _ _ (by simp [o1, o2])
    have hr_o : Disjoint (Finset.univ.image rowPool) (Finset.univ.image okPool) :=
      disjoint_embSlice anc _ _ (by simp [o2])
    have hda_sub : ∀ s : Finset (Fin m), s ⊆ Finset.univ.image anc →
        Disjoint (Finset.univ.image (embRow xStr k₁)) s ∧
        Disjoint (Finset.univ.image (embRow yStr k₁)) s ∧
        Disjoint (Finset.univ.image (embRow xStr k₂)) s ∧
        Disjoint (Finset.univ.image (embRow yStr k₂)) s := fun s hs ↦
      ⟨Disjoint.mono (image_embRow_subset xStr k₁) hs hxa,
       Disjoint.mono (image_embRow_subset yStr k₁) hs hya,
       Disjoint.mono (image_embRow_subset xStr k₂) hs hxa,
       Disjoint.mono (image_embRow_subset yStr k₂) hs hya⟩
    rcases hz₁ with (((h1 | h1) | h1) | h1) | rfl <;>
    rcases hz₂ with (((h2 | h2) | h2) | h2) | h2
    · exact Finset.disjoint_left.mp (disjoint_embRow xStr hne) h1 h2
    · exact Finset.disjoint_left.mp (Disjoint.mono (image_embRow_subset xStr k₁)
        (image_embRow_subset yStr k₂) hxy) h1 h2
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).1 h1 (hS2 h2)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).1 h1 (hR2 h2)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).1 h1
        (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h2.symm⟩)
    · exact Finset.disjoint_left.mp (Disjoint.mono (image_embRow_subset xStr k₂)
        (image_embRow_subset yStr k₁) hxy) h2 h1
    · exact Finset.disjoint_left.mp (disjoint_embRow yStr hne) h1 h2
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.1 h1 (hS2 h2)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.1 h1 (hR2 h2)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.1 h1
        (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h2.symm⟩)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.1 h2 (hS1 h1)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.2 h2 (hS1 h1)
    · exact Finset.disjoint_left.mp (disjoint_embCol dCopy hne) h1 h2
    · exact Finset.disjoint_left.mp hdc_r (hS1 h1) (hR2 h2)
    · exact Finset.disjoint_left.mp hdc_o (hS1 h1)
        (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h2.symm⟩)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.1 h2 (hR1 h1)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.2 h2 (hR1 h1)
    · exact Finset.disjoint_left.mp hdc_r (hS2 h2) (hR1 h1)
    · exact Finset.disjoint_left.mp (disjoint_embRow rowPool hne) h1 h2
    · exact Finset.disjoint_left.mp hr_o (hR1 h1)
        (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, h2.symm⟩)
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.1 h2
        (Finset.mem_image_of_mem _ (Finset.mem_univ k₁))
    · exact Finset.disjoint_left.mp (hda_sub _ (image_embSlice_subset anc _ _)).2.2.2 h2
        (Finset.mem_image_of_mem _ (Finset.mem_univ k₁))
    · exact Finset.disjoint_left.mp hdc_o (hS2 h2) (Finset.mem_image_of_mem _ (Finset.mem_univ k₁))
    · exact Finset.disjoint_left.mp hr_o (hR2 h2) (Finset.mem_image_of_mem _ (Finset.mem_univ k₁))
    · exact hne (okPool.injective h2)
  let cs2 : Fin (2 ^ p) → LayeredCircuit m := fun k ↦
    let r := embRow rowPool k
    let eqAnc : Fin w ↪ Fin m := embSlice (B := w) r 0 (by dsimp only [fpmRowSize]; omega)
    let eqTree : Fin (w - 1) ↪ Fin m :=
      embSlice (B := w - 1) r w (by dsimp only [fpmRowSize]; omega)
    let ltCar : Fin (p + 2) ↪ Fin m :=
      embSlice (B := p + 2) r (w + (w - 1)) (by dsimp only [fpmRowSize]; omega)
    let eqOut := andTreeOut w hw eqAnc eqTree
    let ltOut := ltCar ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
    have hab : Disjoint (Finset.univ.image (embRow xStr k)) (Finset.univ.image (embRow yStr k)) :=
      Disjoint.mono (image_embRow_subset xStr k) (image_embRow_subset yStr k) hxy
    have hae : Disjoint (Finset.univ.image (embRow xStr k)) (Finset.univ.image eqAnc) :=
      Disjoint.mono (image_embRow_subset xStr k)
        ((image_embSlice_subset r _ _).trans
          ((image_embRow_subset rowPool k).trans (image_embSlice_subset anc _ _))) hxa
    have hbe : Disjoint (Finset.univ.image (embRow yStr k)) (Finset.univ.image eqAnc) :=
      Disjoint.mono (image_embRow_subset yStr k)
        ((image_embSlice_subset r _ _).trans
          ((image_embRow_subset rowPool k).trans (image_embSlice_subset anc _ _))) hya
    have het : Disjoint (Finset.univ.image eqAnc) (Finset.univ.image eqTree) :=
      disjoint_embSlice r (off₁ := 0) (B₁ := w) (off₂ := w) (B₂ := w - 1) _ _ (by omega)
    have hdc : Disjoint (Finset.univ.image (embCol dCopy k)) (Finset.univ.image ltCar) :=
      Disjoint.mono (image_embCol_subset dCopy k)
        ((image_embSlice_subset r _ _).trans (image_embRow_subset rowPool k))
        (disjoint_embSlice anc _ _ (by simp [o1]))
    have hle : ltOut ≠ eqOut := by
      intro hEq
      have hm : eqOut ∈ Finset.univ.image eqAnc ∪ Finset.univ.image eqTree :=
        mem_andTreeOut w hw eqAnc eqTree
      rw [← hEq, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact Finset.disjoint_left.mp (disjoint_embSlice r (off₁ := 0) (B₁ := w)
          (off₂ := w + (w - 1)) (B₂ := p + 2) _ _ (by omega)) h1
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.disjoint_left.mp (disjoint_embSlice r (off₁ := w) (B₁ := w - 1)
          (off₂ := w + (w - 1)) (B₂ := p + 2) _ _ (by omega)) h2
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hr_ok : Disjoint (Finset.univ.image r) (Finset.univ.image okPool) :=
      Disjoint.mono_left (image_embRow_subset rowPool k)
        (disjoint_embSlice anc _ _ (by simp [o2]))
    have hlo : ltOut ≠ okPool k :=
      ne_of_disjoint_image (Disjoint.mono_left (image_embSlice_subset r _ _) hr_ok) _ k
    have heo : eqOut ≠ okPool k := by
      intro hEq
      have hm : eqOut ∈ Finset.univ.image r := by
        rcases Finset.mem_union.mp (mem_andTreeOut w hw eqAnc eqTree) with h1 | h2
        · exact image_embSlice_subset r _ _ h1
        · exact image_embSlice_subset r _ _ h2
      exact Finset.disjoint_left.mp hr_ok hm (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    LayeredCircuit.seq
      (eqBitsCircuit hw (embRow xStr k) (embRow yStr k) eqAnc eqTree hab hae hbe het)
      (LayeredCircuit.seq
        (ltConstCircuit k.val (embCol dCopy k) ltCar hdc)
        (impBitGadget ltOut eqOut (okPool k) hle hlo heo))
  have hrow_eval : ∀ k : Fin (2 ^ p), ∃ z_k : Fin m → Bool,
      (cs2 k).eval (ket y₁) = ket z_k ∧
      (∀ j, j ∉ Finset.univ.image (embRow rowPool k) → j ≠ okPool k → z_k j = y₁ j) ∧
      z_k (okPool k) = decide (k.val < decodeBits (x ∘ dReg) →
        readStr x xStr k = readStr x yStr k) := by
    intro k
    let r := embRow rowPool k
    let eqAnc : Fin w ↪ Fin m := embSlice (B := w) r 0 (by dsimp only [fpmRowSize]; omega)
    let eqTree : Fin (w - 1) ↪ Fin m :=
      embSlice (B := w - 1) r w (by dsimp only [fpmRowSize]; omega)
    let ltCar : Fin (p + 2) ↪ Fin m :=
      embSlice (B := p + 2) r (w + (w - 1)) (by dsimp only [fpmRowSize]; omega)
    have hcl_r : ∀ i : Fin (fpmRowSize p w), y₁ (r i) = false := fun i ↦
      hy1_not_dc (2 ^ p * fpmRowSize p w) o1
        (by have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize, o1]; omega) le_rfl _
    have hab : Disjoint (Finset.univ.image (embRow xStr k)) (Finset.univ.image (embRow yStr k)) :=
      Disjoint.mono (image_embRow_subset xStr k) (image_embRow_subset yStr k) hxy
    have hae : Disjoint (Finset.univ.image (embRow xStr k)) (Finset.univ.image eqAnc) :=
      Disjoint.mono (image_embRow_subset xStr k)
        ((image_embSlice_subset r _ _).trans
          ((image_embRow_subset rowPool k).trans (image_embSlice_subset anc _ _))) hxa
    have hbe : Disjoint (Finset.univ.image (embRow yStr k)) (Finset.univ.image eqAnc) :=
      Disjoint.mono (image_embRow_subset yStr k)
        ((image_embSlice_subset r _ _).trans
          ((image_embRow_subset rowPool k).trans (image_embSlice_subset anc _ _))) hya
    have het : Disjoint (Finset.univ.image eqAnc) (Finset.univ.image eqTree) :=
      disjoint_embSlice r (off₁ := 0) (B₁ := w) (off₂ := w) (B₂ := w - 1) _ _ (by omega)
    have hdc : Disjoint (Finset.univ.image (embCol dCopy k)) (Finset.univ.image ltCar) :=
      Disjoint.mono (image_embCol_subset dCopy k)
        ((image_embSlice_subset r _ _).trans (image_embRow_subset rowPool k))
        (disjoint_embSlice anc _ _ (by simp [o1]))
    obtain ⟨u₁, hu1_eval, hu1_off, hu1_out⟩ := eval_eqBitsCircuit_ket hw
      (embRow xStr k) (embRow yStr k) eqAnc eqTree hab hae hbe het y₁
      (fun i ↦ hcl_r _) (fun i ↦ hcl_r _)
    have hu1_lt : ∀ i : Fin (p + 2), u₁ (ltCar i) = false := fun i ↦ by
      rw [hu1_off _ (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice r (off₁ := 0) (B₁ := w) (off₂ := w + (w - 1)) (B₂ := p + 2) _ _
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (fun hm ↦ Finset.disjoint_left.mp
          (disjoint_embSlice r (off₁ := w) (B₁ := w - 1) (off₂ := w + (w - 1)) (B₂ := p + 2) _ _
            (by omega)) hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
      exact hcl_r _
    obtain ⟨u₂, hu2_eval, hu2_off, hu2_out⟩ := eval_ltConstCircuit_ket k.val (embCol dCopy k) ltCar
      hdc u₁ hu1_lt
    have hu2_ok : u₂ (okPool k) = false := by
      have hnot_r : okPool k ∉ Finset.univ.image r := fun hm ↦
        Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := o1) (B₁ := 2 ^ p * fpmRowSize p w)
          (off₂ := o2) (B₂ := 2 ^ p) _ _ (by simp [o2]))
          (image_embRow_subset rowPool k hm) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      rw [hu2_off _ fun hm ↦ hnot_r (image_embSlice_subset r _ _ hm),
        hu1_off _ (fun hm ↦ hnot_r (image_embSlice_subset r _ _ hm))
          (fun hm ↦ hnot_r (image_embSlice_subset r _ _ hm))]
      exact hy1_not_dc (2 ^ p) o2
        (by have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; dsimp only [fpmAncSize, o1, o2]; omega)
        (by dsimp only [o1, o2]; omega) k
    have hu2_eq : u₂ (andTreeOut w hw eqAnc eqTree) =
        decide (readStr x xStr k = readStr x yStr k) := by
      have hnot_lt : andTreeOut w hw eqAnc eqTree ∉ Finset.univ.image ltCar := fun hm ↦ by
        rcases Finset.mem_union.mp (mem_andTreeOut w hw eqAnc eqTree) with h1 | h2
        · exact Finset.disjoint_left.mp (disjoint_embSlice r (off₁ := 0) (B₁ := w)
            (off₂ := w + (w - 1)) (B₂ := p + 2) _ _ (by omega)) h1 hm
        · exact Finset.disjoint_left.mp (disjoint_embSlice r (off₁ := w) (B₁ := w - 1)
            (off₂ := w + (w - 1)) (B₂ := p + 2) _ _ (by omega)) h2 hm
      rw [hu2_off _ hnot_lt, hu1_out]
      have hx_eq : y₁ ∘ embRow xStr k = readStr x xStr k := funext fun c ↦ hy1_x k c
      have hy_eq : y₁ ∘ embRow yStr k = readStr x yStr k := funext fun c ↦ hy1_y k c
      rw [hx_eq, hy_eq]
    have hu2_lt : u₂ (ltCar ⟨p + 1, Nat.lt_succ_self (p + 1)⟩) =
        decide (k.val < decodeBits (x ∘ dReg)) := by
      rw [hu2_out]
      have hmod : k.val % 2 ^ (p + 1) = k.val := Nat.mod_eq_of_lt (by
        have := k.isLt; have : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ]; omega
        omega)
      have hd_eq : u₁ ∘ embCol dCopy k = x ∘ dReg := by
        funext b
        have hnot_r : embCol dCopy k b ∉ Finset.univ.image r := fun hm ↦
          Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := o1)
            (off₂ := o1) (B₂ := 2 ^ p * fpmRowSize p w) _ _ (by simp [o1]))
            (image_embCol_subset dCopy k (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
            (image_embRow_subset rowPool k hm)
        rw [Function.comp_apply, hu1_off _ (fun hm ↦ hnot_r (image_embSlice_subset r _ _ hm))
          (fun hm ↦ hnot_r (image_embSlice_subset r _ _ hm)), embCol_apply, hy1_dc b k]
        rfl
      rw [hmod, hd_eq]
    refine ⟨Function.update u₂ (okPool k) (!(u₂ (ltCar ⟨p + 1, Nat.lt_succ_self (p + 1)⟩) &&
        !u₂ (andTreeOut w hw eqAnc eqTree))), ?_, ?_, ?_⟩
    · dsimp only [cs2]
      simp only [LayeredCircuit.eval_seq]
      rw [hu1_eval, hu2_eval]
      exact eval_impBitGadget_ket _ _ _ _ _ _ u₂ hu2_ok
    · intro j hjr hjo
      rw [Function.update_of_ne hjo,
        hu2_off _ fun hm ↦ hjr (image_embSlice_subset r _ _ hm),
        hu1_off _ (fun hm ↦ hjr (image_embSlice_subset r _ _ hm))
          (fun hm ↦ hjr (image_embSlice_subset r _ _ hm))]
    · rw [Function.update_self, hu2_lt, hu2_eq]
      by_cases hlt : k.val < decodeBits (x ∘ dReg) <;>
        by_cases heq : readStr x xStr k = readStr x yStr k <;>
        simp [hlt, heq]
  obtain ⟨y₂, hy2_eval, hy2_off, hy2_in⟩ := eval_parList_disjoint_ket cs2 _ W2
    (fun k ↦ by
      intro z hz
      simp only [cs2, LayeredCircuit.wireSet_seq, Finset.mem_union] at hz
      rcases hz with h1 | (h2 | h3)
      · have hm := wireSet_eqBitsCircuit_subset hw _ _ _ _ _ _ _ _ h1
        simp only [Finset.mem_union] at hm
        rcases hm with ((h | h) | h) | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ h)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ h)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · have hm := wireSet_ltConstCircuit_subset k.val _ _ _ h2
        rcases Finset.mem_union.mp hm with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · rw [wireSet_impBitGadget] at h3
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (image_embSlice_subset _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
        · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    hW2_disj y₁ (fun k ↦ by
      obtain ⟨zk, h1, h2, _⟩ := hrow_eval k
      exact ⟨zk, h1, fun j hj ↦ h2 j (fun hm ↦ hj (Finset.mem_union_left _
        (Finset.mem_union_right _ hm))) (fun hm ↦ hj (Finset.mem_union_right _
        (Finset.mem_singleton.mpr hm)))⟩)
  rw [hy2_eval]
  have hy2_not_anc : ∀ j, j ∉ Finset.univ.image anc → y₂ j = x j := fun j hj ↦ by
    by_cases hW : ∃ k, j ∈ W2 k
    · rcases hW with ⟨k, hjk⟩
      obtain ⟨zk, hzk_eval, hy2_eq⟩ := hy2_in k j hjk
      obtain ⟨zk', hzk'_eval, hzk'_off, _⟩ := hrow_eval k
      have hzk_eq := congrFun (ket_injective (hzk_eval.symm.trans hzk'_eval)) j
      rw [hy2_eq, hzk_eq, hzk'_off j
        (fun hm ↦ hj (image_embSlice_subset anc _ _ (image_embRow_subset rowPool k hm)))
        (fun hm ↦ hj (hm ▸ image_embSlice_subset anc _ _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))),
        hy1_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))]
    · push Not at hW
      rw [hy2_off j hW, hy1_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))]
  have hy2_tree : ∀ i : Fin (2 ^ p - 1), y₂ (treeAnc i) = false := fun i ↦ by
    have hnot : ∀ k : Fin (2 ^ p), treeAnc i ∉ W2 k := fun k hm ↦ by
      have ht_anc : treeAnc i ∈ Finset.univ.image anc :=
        image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp only [W2, Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with (((h | h) | h) | h) | h
      · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k h) ht_anc
      · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k h) ht_anc
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := o1)
          (off₂ := o3) (B₂ := 2 ^ p - 1) _ _ (by dsimp only [o1, o2, o3]; omega))
          (image_embCol_subset dCopy k h) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := o1)
          (B₁ := 2 ^ p * fpmRowSize p w) (off₂ := o3) (B₂ := 2 ^ p - 1) _ _
            (by dsimp only [o2, o3]; omega))
          (image_embRow_subset rowPool k h) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := o2) (B₁ := 2 ^ p)
          (off₂ := o3) (B₂ := 2 ^ p - 1) _ _ (by dsimp only [o3]; omega))
          (h ▸ Finset.mem_image_of_mem okPool (Finset.mem_univ k))
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hy2_off _ hnot, hy1_not_dc (2 ^ p - 1) o3 (by dsimp only [fpmAncSize, o1, o2, o3]; omega)
      (by dsimp only [o1, o2, o3]; omega) i]
  have hy2_ok : ∀ k : Fin (2 ^ p),
      y₂ (okPool k) = decide (k.val < decodeBits (x ∘ dReg) →
        readStr x xStr k = readStr x yStr k) := fun k ↦ by
    obtain ⟨zk, hzk_eval, hy2_eq⟩ := hy2_in k (okPool k)
      (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    obtain ⟨zk', hzk'_eval, _, hzk'_ok⟩ := hrow_eval k
    rw [hy2_eq, congrFun (ket_injective (hzk_eval.symm.trans hzk'_eval)) (okPool k), hzk'_ok]
  -- Stage 3: AND-tree over okPool
  obtain ⟨y₃, hy3_eval, hy3_off, hy3_out⟩ := eval_andTree_ket (2 ^ p) Nat.one_le_two_pow
    okPool treeAnc _ y₂ hy2_tree
  refine ⟨y₃, hy3_eval, ?_, ?_⟩
  · intro j hj
    rw [hy3_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm)), hy2_not_anc j hj]
  · change y₃ (andTreeOut (2 ^ p) Nat.one_le_two_pow okPool treeAnc) = _
    rw [hy3_out]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, phiPred_zero_zero_iff (readStr x xStr) (readStr x yStr) hd]
    constructor
    · intro h t ht
      have := h ⟨t, by omega⟩
      rw [hy2_ok, decide_eq_true_eq] at this
      exact this ht
    · intro h k
      rw [hy2_ok, decide_eq_true_eq]
      exact fun hlt ↦ h k.val hlt

/-- **Fixed Prefix Matching `FPM`** (`arXiv:2309.01250`, Section 4, `main.tex:396-404`, Table 2):
cleanly XORs `phiPred x y 0 0 d` into target qubit `out` (for `d ≤ 2^p`) and uncomputes all
`fpmAncSize p w` ancillas via Bennett uncomputation, in depth `≤ 10 * p + 2 ⌈log₂ w⌉ + 23`. -/
noncomputable def fpmCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (fpmAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hoa : out ∉ Finset.univ.image anc) : LayeredCircuit m :=
  let comp := fpmCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda
  have hne : fpmOutWire anc ≠ out := fun h ↦ hoa (h ▸ mem_fpmOutWire anc)
  let _ := hxo; let _ := hyo; let _ := hdo
  bennettOracle comp (fpmOutWire anc) out hne

theorem depth_fpmCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (fpmAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hoa : out ∉ Finset.univ.image anc) :
    (fpmCircuit hw xStr yStr dReg out anc hxy hxd hxo hxa hyd hyo hya hdo hda hoa).depth ≤
      10 * p + 2 * Nat.clog 2 w + 23 := by
  simp only [fpmCircuit, depth_bennettOracle]
  have h := depth_fpmCompute_le hw xStr yStr dReg anc hxy hxd hxa hyd hya hda
  omega

theorem wireSet_fpmCircuit_subset {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (fpmAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hoa : out ∉ Finset.univ.image anc) :
    (fpmCircuit hw xStr yStr dReg out anc hxy hxd hxo hxa hyd hyo hya hdo hda hoa).wireSet ⊆
      insert out (Finset.univ.image xStr ∪ Finset.univ.image yStr ∪
        Finset.univ.image dReg ∪ Finset.univ.image anc) := by
  intro j hj
  simp only [fpmCircuit, wireSet_bennettOracle, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hj
  rcases hj with h | (rfl | rfl)
  · exact Finset.mem_insert_of_mem
      (wireSet_fpmCompute_subset hw xStr yStr dReg anc hxy hxd hxa hyd hya hda h)
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_fpmOutWire anc))
  · exact Finset.mem_insert_self _ _

/-- Exact computational-basis action of `fpmCircuit`: XORs `phiPred x y 0 0 d` into `out`
(for `d ≤ 2^p`) while preserving `xStr`, `yStr`, `dReg`, all ancillas, and all external wires. -/
theorem eval_fpmCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m)
    (anc : Fin (fpmAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hoa : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hclean : ∀ i : Fin (fpmAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (fpmCircuit hw xStr yStr dReg out anc hxy hxd hxo hxa hyd hyo hya hdo hda hoa).eval (ket x) =
      ket (Function.update x out
        (x out ^^ phiPred (readStr x xStr) (readStr x yStr) 0 0 (decodeBits (x ∘ dReg)))) := by
  have hout_not : out ∉ (fpmCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda).wireSet := by
    intro hm
    have hs := wireSet_fpmCompute_subset hw xStr yStr dReg anc hxy hxd hxa hyd hya hda hm
    simp only [Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h
    · exact hxo h
    · exact hyo h
    · exact hdo h
    · exact hoa h
  obtain ⟨y, hy_eval, _, hy_out⟩ := eval_fpmCompute_ket hw xStr yStr dReg anc hxy hxd hxa
    hyd hya hda x hclean hd
  unfold fpmCircuit
  rw [eval_bennettOracle_ket _ _ _ _ hout_not hy_eval, hy_out]

end

end Papers.arxiv_2309_01250
